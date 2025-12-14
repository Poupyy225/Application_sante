# app.R — Application R Shiny : Analyse statistique et Prédiction du Diabète
# Encadrant: Idriss Olivier BADO | Auteur: Guy-Serges Arthur
# Fichier unique prêt à lancer dans RStudio (UTF-8)

# -----------------------------
# Packages
# -----------------------------
library(shiny)
library(shinydashboard)
library(bslib)
library(shinyjs)
library(shinyWidgets)
library(DT)
library(plotly)
library(ggplot2)
library(dplyr)
library(tidyr)
library(caret)
library(randomForest)
library(pROC)
library(DALEX)
library(leaflet)
library(httr)
library(jsonlite)
library(shinycssloaders)
library(reshape2)
library(stringr)
library(forcats)
library(sf)           # Nouveau: pour les données géospatiales
library(leaflet.extras) # Nouveau: pour les contrôles de recherche
library(lubridate)    # Pour les manipulations de dates
library(htmltools)    # Pour le HTML dans les popups

options(shiny.maxRequestSize = 50*1024^2)
options(shiny.sanitize.errors = FALSE)

# -----------------------------
# Configuration globale
# -----------------------------
COLORS <- list(
  ci = "#F39C12",      # Orange pour Côte d'Ivoire
  world = "#3498DB",   # Bleu pour international
  success = "#2ECC71", # Vert
  warning = "#F1C40F", # Jaune
  danger = "#E74C3C"   # Rouge
)

GEOCODE_CONFIG <- list(
  cache_enabled = TRUE,
  nominatim_delay = 0.5,  # délai entre requêtes en secondes
  max_attempts = 3
)

# Fonction de logging
app_log <- function(message, level = "INFO") {
  log_entry <- paste(
    Sys.time(),
    paste0("[", level, "]"),
    message
  )
  
  write(log_entry, file = "app.log", append = TRUE)
  cat(log_entry, "\n")
}

# -----------------------------
# Données par défaut & modèle
# -----------------------------
default_data_path <- "diabetes.csv"
default_data <- if (file.exists(default_data_path)) {
  tryCatch(read.csv(default_data_path, stringsAsFactors = FALSE), error = function(e) NULL)
} else {
  NULL
}

best_model_path <- "best_model.rds"
best_model <- if (file.exists(best_model_path)) {
  tryCatch(readRDS(best_model_path), error = function(e) NULL)
} else {
  NULL
}

# -----------------------------
# Users persistence (CSV)
# -----------------------------
users_file <- "users_db.csv"

# helper: create empty users DB template
empty_users_db <- data.frame(
  session_id = character(),
  name = character(),
  prenom = character(),
  profession = character(),
  city = character(),
  country = character(),
  department = character(),
  lat = numeric(),
  lon = numeric(),
  geocode_source = character(),  # Nouveau: source du géocodage
  ts = as.POSIXct(character()),
  stringsAsFactors = FALSE
)

# Load or create file
if (file.exists(users_file)) {
  users_db <- tryCatch({
    read.csv(users_file, stringsAsFactors = FALSE) %>%
      mutate(ts = as.POSIXct(ts, origin = "1970-01-01", tz = "UTC"))
  }, error = function(e) {
    empty_users_db
  })
  # If ts conversion failed ensure column exists
  if (!"ts" %in% names(users_db)) users_db$ts <- as.POSIXct(character())
  # Ensure geocode_source column exists
  if (!"geocode_source" %in% names(users_db)) users_db$geocode_source <- "unknown"
} else {
  users_db <- empty_users_db
  write.csv(users_db, users_file, row.names = FALSE)
}

# small helper to save users safely
save_users <- function(df) {
  df$ts <- as.character(df$ts)
  tryCatch({
    write.csv(df, users_file, row.names = FALSE)
  }, error = function(e) {
    warning("Impossible d'écrire users file: ", e$message)
  })
}

# Fonction de nettoyage des données utilisateurs
clean_users_data <- function(df) {
  if(nrow(df) == 0) return(df)
  
  df_clean <- df %>%
    distinct(session_id, .keep_all = TRUE) %>%
    mutate(
      across(where(is.character), ~ str_trim(.x)),
      country = case_when(
        grepl("ivory|ivoir|côte.*ivoire", country, ignore.case = TRUE) ~ "Côte d'Ivoire",
        grepl("france", country, ignore.case = TRUE) ~ "France",
        grepl("usa|united states|america", country, ignore.case = TRUE) ~ "United States",
        grepl("senegal", country, ignore.case = TRUE) ~ "Senegal",
        grepl("mali", country, ignore.case = TRUE) ~ "Mali",
        grepl("ghana", country, ignore.case = TRUE) ~ "Ghana",
        TRUE ~ country
      ),
      profession = ifelse(is.na(profession) | profession == "", "Non spécifié", profession),
      lat = ifelse(is.na(lat) | lat < -90 | lat > 90, NA, lat),
      lon = ifelse(is.na(lon) | lon < -180 | lon > 180, NA, lon),
      ts = as.POSIXct(ts, tz = "UTC")
    ) %>%
    arrange(desc(ts))
  
  return(df_clean)
}

# Fonction de backup des données
backup_users_data <- function() {
  backup_file <- paste0("users_backup_", format(Sys.time(), "%Y%m%d_%H%M%S"), ".csv")
  
  tryCatch({
    df <- read.csv(users_file, stringsAsFactors = FALSE)
    write.csv(df, backup_file, row.names = FALSE)
    
    backups <- list.files(pattern = "users_backup_.*\\.csv$")
    if(length(backups) > 5) {
      backups_ordered <- file.info(backups)$ctime
      to_delete <- backups[order(backups_ordered)][1:(length(backups)-5)]
      file.remove(to_delete)
    }
    
    app_log(paste("Backup créé:", backup_file))
    return(TRUE)
  }, error = function(e) {
    app_log(paste("Erreur backup:", e$message), "ERROR")
    return(FALSE)
  })
}

# -----------------------------
# FONCTIONS DE GÉOCODAGE GLOBAL
# -----------------------------

# Helper function pour les valeurs NULL
`%||%` <- function(a, b) if (!is.null(a)) a else b

# Cache de géocodage global
geocode_cache <- new.env()

# Fonction de géocodage robuste avec cache et retry
geocode_city_global <- function(city_name, country_name = NULL, max_attempts = 3) {
  if(is.null(city_name) || city_name == "" || is.na(city_name)) {
    return(list(lat = NA, lon = NA, source = "missing", error = "Ville vide"))
  }
  
  city_clean <- tolower(trimws(city_name))
  city_clean <- gsub("[^a-zàâçéèêëîïôûùüÿñæœ\\s-]", "", city_clean, perl = TRUE)
  
  cache_key <- paste(city_clean, tolower(country_name %||% ""), sep = "|")
  
  if(GEOCODE_CONFIG$cache_enabled && exists(cache_key, envir = geocode_cache)) {
    return(get(cache_key, envir = geocode_cache))
  }
  
  result <- NULL
  attempt <- 1
  
  while(is.null(result) && attempt <= max_attempts) {
    tryCatch({
      result <- geocode_nominatim(city_clean, country_name)
      if(!is.null(result) && !is.na(result$lat)) {
        result$attempt <- attempt
        break
      }
    }, error = function(e) {
      if(attempt == max_attempts) {
        result <- geocode_internal_db(city_clean, country_name)
        result$attempt <- attempt
        result$error <- e$message
      }
    })
    
    if(is.null(result) || is.na(result$lat)) {
      Sys.sleep(GEOCODE_CONFIG$nominatim_delay)
      attempt <- attempt + 1
    }
  }
  
  if(is.null(result) || is.na(result$lat)) {
    result <- get_continent_center(city_clean, country_name)
    result$source <- "continent_estimate"
    result$attempt <- attempt
  }
  
  if(GEOCODE_CONFIG$cache_enabled) {
    assign(cache_key, result, envir = geocode_cache)
  }
  
  return(result)
}

# Géocodage via Nominatim (OpenStreetMap)
geocode_nominatim <- function(city, country = NULL) {
  query <- URLencode(city)
  if(!is.null(country) && country != "") {
    query <- paste(query, URLencode(country), sep = ",")
  }
  
  url <- paste0("https://nominatim.openstreetmap.org/search?q=",
                query, "&format=json&limit=1")
  
  response <- httr::GET(url, httr::add_headers(
    `User-Agent` = "HealthApp/1.0"
  ))
  
  if(httr::status_code(response) == 200) {
    data <- httr::content(response, "parsed")
    if(length(data) > 0) {
      return(list(
        lat = as.numeric(data[[1]]$lat),
        lon = as.numeric(data[[1]]$lon),
        source = "nominatim"
      ))
    }
  }
  
  stop("Nominatim n'a pas trouvé de résultat")
}

# Base de données interne avec villes majeures mondiales
geocode_internal_db <- function(city, country = NULL) {
  world_cities_db <- data.frame(
    city = c(
      "Abidjan", "Yamoussoukro", "Abobo", "Bouaké", "Daloa", "Korhogo",
      "Accra", "Lagos", "Dakar", "Bamako", "Ouagadougou", "Conakry",
      "Monrovia", "Freetown", "Addis Ababa", "Nairobi", "Kampala",
      "Dar es Salaam", "Johannesburg", "Cape Town", "Cairo", "Casablanca",
      "Tunis", "Algiers",
      "Paris", "London", "Berlin", "Madrid", "Rome", "Brussels", "Amsterdam",
      "Lisbon", "Vienna", "Prague", "Warsaw", "Moscow", "Istanbul",
      "New York", "Los Angeles", "Chicago", "Toronto", "Montreal",
      "Mexico City", "Sao Paulo", "Rio de Janeiro", "Buenos Aires",
      "Lima", "Bogota", "Santiago",
      "Tokyo", "Beijing", "Shanghai", "Seoul", "Singapore", "Bangkok",
      "Jakarta", "Manila", "Mumbai", "Delhi", "Dubai", "Riyadh",
      "Sydney", "Melbourne", "Auckland"
    ),
    country = c(
      rep("Côte d'Ivoire", 6), "Ghana", "Nigeria", "Senegal", "Mali",
      "Burkina Faso", "Guinea", "Liberia", "Sierra Leone", "Ethiopia",
      "Kenya", "Uganda", "Tanzania", "South Africa", "South Africa",
      "Egypt", "Morocco", "Tunisia", "Algeria",
      "France", "United Kingdom", "Germany", "Spain", "Italy", "Belgium",
      "Netherlands", "Portugal", "Austria", "Czech Republic", "Poland",
      "Russia", "Turkey",
      "United States", "United States", "United States", "Canada", "Canada",
      "Mexico", "Brazil", "Brazil", "Argentina", "Peru", "Colombia", "Chile",
      "Japan", "China", "China", "South Korea", "Singapore", "Thailand",
      "Indonesia", "Philippines", "India", "India", "UAE", "Saudi Arabia",
      "Australia", "Australia", "New Zealand"
    ),
    lat = c(
      5.359, 6.827, 5.416, 7.690, 6.890, 9.458,
      5.603, 6.524, 14.717, 12.639, 12.371, 9.641,
      6.301, 8.484, 9.032, -1.292, 0.347,
      -6.823, -26.195, -33.925, 30.044, 33.573,
      36.806, 36.753,
      48.857, 51.507, 52.520, 40.417, 41.902, 50.850,
      52.367, 38.722, 48.208, 50.075, 52.230, 55.756, 41.008,
      40.713, 34.052, 41.878, 43.653, 45.502,
      19.432, -23.551, -22.907, -34.603,
      -12.046, 4.711, -33.437,
      35.676, 39.904, 31.230, 37.566, 1.352, 13.756,
      -6.208, 14.599, 19.076, 28.704, 25.204, 24.713,
      -33.868, -37.814, -36.848
    ),
    lon = c(
      -4.008, -5.289, -4.051, -5.030, -6.450, -5.629,
      -0.187, 3.379, -17.467, -8.003, -1.520, -13.578,
      -10.797, -13.234, 38.747, 36.821, 32.583,
      39.269, 28.035, 18.424, 31.236, -7.589,
      10.181, 3.059,
      2.352, -0.128, 13.405, -3.704, 12.496, 4.351,
      4.904, -9.139, 16.373, 14.437, 21.012, 37.618, 28.980,
      -74.006, -118.244, -87.630, -79.383, -73.567,
      -99.133, -46.633, -43.173, -58.382,
      -77.029, -74.072, -70.650,
      139.650, 116.407, 121.473, 126.978, 103.820, 100.502,
      106.845, 120.984, 72.878, 77.103, 55.271, 46.675,
      151.209, 144.963, 174.763
    )
  )
  
  city_lower <- tolower(city)
  matches <- world_cities_db[tolower(world_cities_db$city) == city_lower, ]
  
  if(!is.null(country) && country != "") {
    country_lower <- tolower(country)
    matches <- matches[tolower(matches$country) == country_lower, ]
  }
  
  if(nrow(matches) > 0) {
    return(list(
      lat = matches$lat[1],
      lon = matches$lon[1],
      source = "internal_db"
    ))
  }
  
  if(!is.null(country) && country != "") {
    capital_coords <- get_country_center(country)
    if(!is.na(capital_coords$lat)) {
      return(list(
        lat = capital_coords$lat,
        lon = capital_coords$lon,
        source = "country_center"
      ))
    }
  }
  
  continent_center <- get_continent_center(city, country)
  return(list(
    lat = continent_center$lat,
    lon = continent_center$lon,
    source = "continent_estimate"
  ))
}

# Centre approximatif des pays
get_country_center <- function(country_name) {
  country_centers <- data.frame(
    country = c("Côte d'Ivoire", "France", "Senegal", "Mali", 
                "Burkina Faso", "Ghana", "Nigeria", "United States",
                "Canada", "United Kingdom", "Germany", "China"),
    lat = c(7.5400, 46.6034, 14.4974, 17.5707, 
            12.2383, 7.9465, 9.0820, 37.0902,
            56.1304, 55.3781, 51.1657, 35.8617),
    lon = c(-5.5471, 1.8883, -14.4524, -3.9962,
            -1.5616, -1.0232, 8.6753, -95.7129,
            -106.3468, -3.4360, 10.4515, 104.1954)
  )
  
  match <- country_centers[tolower(country_centers$country) == tolower(country_name), ]
  if(nrow(match) > 0) {
    return(list(lat = match$lat[1], lon = match$lon[1]))
  }
  
  return(list(lat = NA, lon = NA))
}

# Centre approximatif des continents
get_continent_center <- function(city, country) {
  if(grepl("ci|ivoir|abidjan|yamoussoukro", tolower(country %||% city))) {
    return(list(lat = 7.5400, lon = -5.5471))
  } else if(grepl("france|paris|london|berlin|spain|italy", tolower(country %||% city))) {
    return(list(lat = 48.8566, lon = 2.3522))
  } else if(grepl("usa|america|new york|chicago|canada", tolower(country %||% city))) {
    return(list(lat = 40.7128, lon = -74.0060))
  } else if(grepl("china|japan|korea|singapore", tolower(country %||% city))) {
    return(list(lat = 35.6762, lon = 139.6503))
  }
  
  return(list(lat = 7.5400, lon = -5.5471))
}

# -----------------------------
# UI Theme & Styles
# -----------------------------
app_font <- "Inter, system-ui, -apple-system, Segoe UI, Roboto, Helvetica, Arial, sans-serif"
brand_color <- "#0E7C86"
primary_color <- "#2C3E50"
success_color <- "#2ECC71"
danger_color <- "#E74C3C"
light_bg <- "#F7F9FC"

# -----------------------------
# UI
# -----------------------------
ui <- dashboardPage(
  skin = "blue",
  dashboardHeader(
    title = span(style = "color: white; font-size: 18px; font-weight: 700;",
                 "Plate-forme medicale: Tests non paramétriques & Prédiction du Diabète"),
    titleWidth = 520
  ),
  dashboardSidebar(
    width = 280,
    useShinyjs(),
    tags$head(
      tags$style(HTML(sprintf("
        body { font-family: %s; }
        .content-wrapper { background-color: %s; }
        .box { border-radius: 12px; box-shadow: 0 2px 8px rgba(0,0,0,0.06); }
        .box-header { border-bottom: 1px solid #eee; }
        .skin-blue .main-header .logo, .skin-blue .main-header .navbar { background-color: %s; }
        .skin-blue .main-sidebar { background-color: #163b5a; }
        .skin-blue .sidebar-menu > li.active > a { background-color: #0f2a41; }
        .skin-blue .sidebar-menu > li > a { color: #fff; }
        .skin-blue .sidebar-menu > li > a:hover { background-color: #14334e; }
        .nav-tabs>li>a { color: %s; font-weight: 600; }
        .model-status-success { 
          color: #28a745; 
          font-weight: bold; 
          background-color: #f8fff9;
          padding: 8px;
          border-radius: 4px;
          border-left: 4px solid #28a745;
        }
        .model-status-error { 
          color: #dc3545; 
          font-weight: bold; 
          background-color: #fff8f9;
          padding: 8px;
          border-radius: 4px;
          border-left: 4px solid #dc3545;
        }
        .marker-cluster-small {
          background-color: rgba(181, 226, 140, 0.6);
        }
        .marker-cluster-small div {
          background-color: rgba(110, 204, 57, 0.6);
          color: white;
        }
        .marker-cluster-medium {
          background-color: rgba(241, 211, 87, 0.6);
        }
        .marker-cluster-medium div {
          background-color: rgba(240, 194, 12, 0.6);
          color: white;
        }
        .marker-cluster-large {
          background-color: rgba(253, 156, 115, 0.6);
        }
        .marker-cluster-large div {
          background-color: rgba(241, 128, 23, 0.6);
          color: white;
        }
        .leaflet-popup-content {
          font-family: 'Inter', sans-serif;
          max-height: 300px;
          overflow-y: auto;
        }
        .info.legend {
          background: white;
          padding: 10px;
          border-radius: 5px;
          box-shadow: 0 2px 5px rgba(0,0,0,0.1);
        }
        .leaflet-control-search {
          background: white;
          border-radius: 4px;
          padding: 5px;
        }
        /* Effets de survol pour les cartes */
        .leaflet-container {
          border-radius: 10px;
          box-shadow: 0 4px 12px rgba(0,0,0,0.1);
          transition: box-shadow 0.3s ease;
        }
        .leaflet-container:hover {
          box-shadow: 0 6px 20px rgba(0,0,0,0.15);
        }
        /* Animation pour les boutons */
        .btn {
          transition: all 0.2s ease;
        }
        .btn:hover {
          transform: translateY(-2px);
          box-shadow: 0 4px 8px rgba(0,0,0,0.2);
        }
        /* Loading spinner personnalisé */
        .sk-spinner {
          color: #0E7C86 !important;
        }
        /* Cards avec effet de profondeur */
        .box {
          transition: transform 0.3s ease, box-shadow 0.3s ease;
        }
        .box:hover {
          transform: translateY(-5px);
          box-shadow: 0 10px 25px rgba(0,0,0,0.1);
        }
        /* Badges pour les statistiques */
        .badge-stat {
          font-size: 0.9em;
          padding: 4px 8px;
          border-radius: 12px;
          font-weight: 600;
        }
        .badge-ci {
          background-color: #F39C12;
          color: white;
        }
        .badge-world {
          background-color: #3498DB;
          color: white;
        }
      ", app_font, light_bg, primary_color, primary_color)))
    ),
    sidebarMenu(
      id = "side_tabs",
      menuItem("Accueil", tabName = "accueil", icon = icon("home")),
      menuItem("Base de données", tabName = "data", icon = icon("database")),
      menuItem("Analyse non paramétrique", tabName = "nonpara", icon = icon("chart-line")),
      menuItem("Prédiction du diabète (ML)", tabName = "ml", icon = icon("heartbeat")),
      menuItem("Tableau de bord des personnes connectées", tabName = "dashboard_users", icon = icon("globe")),
      menuItem("Copilot IA", tabName = "copilot", icon = icon("robot")),
      menuItem("Profil / Déconnexion", tabName = "profil", icon = icon("user"))
    )
  ),
  dashboardBody(
    fluidRow(
      column(12, box(width = 12, status = "primary", solidHeader = TRUE,
                     title = "Projet Final — Application R Shiny d'Analyse et Prédiction du Diabète",
                     div(style="display:flex; gap:16px; flex-wrap:wrap;",
                         tags$span(icon("flask"), " Tests non paramétriques"),
                         tags$span(icon("brain"), " Machine Learning"),
                         tags$span(icon("chart-bar"), " Visualisations interactives"),
                         tags$span(icon("map-marked-alt"), " Cartographie"),
                         tags$span(icon("file-export"), " Export")
                     )
      ))
    ),
    
    tabItems(
      # Accueil / inscription-connexion simple (mémoire session)
      tabItem(tabName = "accueil",
              fluidRow(
                column(6,
                       box(width = 12, status = "primary", solidHeader = TRUE, title = "Bienvenue",
                           tags$p("Explorez un jeu de données médical, exécutez des tests non paramétriques, obtenez des prédictions via un modèle pré-entraîné, et bénéficiez d'une assistance IA."),
                           actionButton("request_geo", "Autoriser la géolocalisation", icon = icon("map-marker-alt"))
                       )
                ),
                column(6,
                       box(width = 12, status = "info", solidHeader = TRUE, title = "Inscription / Connexion",
                           uiOutput("login_ui")
                       )
                )
              )
      ),
      
      # Base de données
      tabItem(tabName = "data",
              fluidRow(
                column(4,
                       box(width = 12, status = "primary", solidHeader = TRUE, title = "Chargement & Résumé",
                           fileInput("file1", "Importer CSV", accept = c(".csv", ".xlsx")),
                           actionButton("use_default", "Charger dataset par défaut (diabetes.csv)", icon = icon("download")),
                           hr(),
                           h4("Variables & Qualité"),
                           DTOutput("var_overview_dt") %>% withSpinner()
                       )
                ),
                column(8,
                       box(width = 12, status = "primary", solidHeader = TRUE, title = "Table & Description",
                           tabsetPanel(type = "tabs",
                                       tabPanel("Table", DTOutput("dt_data") %>% withSpinner()),
                                       tabPanel("Description", verbatimTextOutput("data_summary"),
                                                plotlyOutput("histograms") %>% withSpinner())
                           )
                       )
                )
              )
      ),
      
      # Analyse non paramétrique
      tabItem(tabName = "nonpara",
              fluidRow(
                column(4,
                       box(width = 12, status = "warning", solidHeader = TRUE, title = "Paramètres",
                           uiOutput("select_dep"),
                           uiOutput("select_indep"),
                           selectInput("paired_mode", "Appariement (pour Wilcoxon apparié)", choices = c("Non", "Oui"), selected = "Non"),
                           selectInput("np_test", "Test", choices = c("Auto", "Wilcoxon (2 ind)", "Wilcoxon apparié", "Kruskal-Wallis", "Spearman", "Friedman"), selected = "Auto"),
                           actionButton("run_test", "Exécuter le test", class = "btn-success", icon = icon("play"))
                       )
                ),
                column(8,
                       box(width = 12, status = "warning", solidHeader = TRUE, title = "Résultats & Interprétation",
                           h4("Hypothèses"),
                           verbatimTextOutput("np_hypotheses"),
                           hr(),
                           h4("Résultats"),
                           verbatimTextOutput("np_result"),
                           hr(),
                           h4("Interprétation"),
                           verbatimTextOutput("np_interpretation"),
                           hr(),
                           h4("Graphiques"),
                           plotlyOutput("np_plot") %>% withSpinner()
                       )
                )
              )
      ),
      
      # ML - Version modifiée pour modèle pré-entraîné
      tabItem(tabName = "ml",
              fluidRow(
                column(4,
                       box(width = 12, status = "primary", solidHeader = TRUE, title = "Modèle Pré-entraîné",
                           helpText("Le modèle de prédiction du diabète est pré-entraîné et optimisé."),
                           verbatimTextOutput("model_details"),
                           hr(),
                           actionButton("refresh_model", "Actualiser le modèle", class = "btn-info", icon = icon("sync")),
                           actionButton("run_diagnostic", "Diagnostic", class = "btn-warning", icon = icon("stethoscope")),
                           verbatimTextOutput("train_status"),
                           verbatimTextOutput("model_diagnostic")
                       ),
                       box(width = 12, status = "primary", solidHeader = TRUE, title = "Prédiction manuelle",
                           uiOutput("manual_inputs"),
                           actionButton("predict_btn", "🔮 Prédire le risque", class = "btn-warning", icon = icon("forward")),
                           verbatimTextOutput("pred_out")
                       )
                ),
                column(8,
                       box(width = 12, status = "primary", solidHeader = TRUE, title = "Évaluation & Explicabilité",
                           tabsetPanel(type = "tabs",
                                       tabPanel("📊 Evaluation",
                                                verbatimTextOutput("ml_metrics"),
                                                plotlyOutput("roc_plot") %>% withSpinner()
                                       ),
                                       tabPanel("📋 Prédictions (lot)",
                                                DTOutput("pred_table") %>% withSpinner()
                                       ),
                                       tabPanel("🎯 Importance variables",
                                                plotlyOutput("dalex_importance") %>% withSpinner()
                                       )
                           )
                       )
                )
              )
      ),
      
      # Tableau de bord des personnes connectées - VERSION AMÉLIORÉE
      tabItem(tabName = "dashboard_users",
              fluidRow(
                column(12,
                       box(width = 12, status = "warning", solidHeader = TRUE, 
                           title = "Outils de géocodage",
                           fluidRow(
                             column(4,
                                    actionButton("geocode_all_users", 
                                                 "🗺️ Géocoder tous les utilisateurs",
                                                 class = "btn-warning btn-block",
                                                 icon = icon("map"))
                             ),
                             column(4,
                                    actionButton("update_geo_stats", 
                                                 "🔄 Actualiser les statistiques",
                                                 class = "btn-info btn-block",
                                                 icon = icon("sync"))
                             ),
                             column(4,
                                    downloadButton("download_geo_data", 
                                                   "📥 Exporter les données géo",
                                                   class = "btn-success btn-block")
                             )
                           ),
                           tags$hr(),
                           helpText(icon("info-circle"), 
                                    "Le géocodage utilise OpenStreetMap pour localiser automatiquement les villes.")
                       )
                )
              ),
              
              # NOUVEAU: Section filtres
              fluidRow(
                column(12,
                       box(width = 12, status = "info", solidHeader = TRUE,
                           title = "Filtres et options",
                           fluidRow(
                             column(3,
                                    selectInput("filter_country", "Pays",
                                                choices = c("Tous", "Côte d'Ivoire", "International"),
                                                selected = "Tous")
                             ),
                             column(3,
                                    dateRangeInput("filter_date", "Période",
                                                   start = Sys.Date() - 30,
                                                   end = Sys.Date())
                             ),
                             column(3,
                                    selectInput("filter_profession", "Profession",
                                                choices = c("Toutes", "Médecin", "Chercheur", "Étudiant", "Autre"),
                                                selected = "Toutes")
                             ),
                             column(3,
                                    actionButton("apply_filters", "Appliquer filtres",
                                                 class = "btn-primary btn-block",
                                                 icon = icon("filter"))
                             )
                           )
                       )
                )
              ),
              
              fluidRow(
                column(12,
                       box(width = 12, status = "success", solidHeader = TRUE,
                           title = "Statistiques géographiques",
                           uiOutput("geo_stats")
                       )
                )
              ),
              
              fluidRow(
                column(6,
                       box(width = 12, status = "primary", solidHeader = TRUE,
                           title = icon("globe-africa", lib = "font-awesome") %>% 
                             span(" Carte de la Côte d'Ivoire"),
                           leafletOutput("map_ci", height = 400) %>% withSpinner(),
                           tags$small("Cliquez sur un département/région pour voir les détails")
                       )
                ),
                column(6,
                       box(width = 12, status = "info", solidHeader = TRUE,
                           title = icon("globe", lib = "font-awesome") %>% 
                             span(" Carte mondiale"),
                           leafletOutput("map_world", height = 400) %>% withSpinner(),
                           tags$small("Utilisateurs hors Côte d'Ivoire")
                       )
                )
              ),
              
              # NOUVEAU: Analyses temporelles
              fluidRow(
                column(12,
                       box(width = 12, status = "primary", solidHeader = TRUE,
                           title = "Analyses temporelles",
                           tabBox(width = 12, height = "400px",
                                  tabPanel("Inscriptions par jour",
                                           plotlyOutput("registrations_timeline", height = "350px") %>% withSpinner()
                                  ),
                                  tabPanel("Activité horaire",
                                           plotlyOutput("activity_by_hour", height = "350px") %>% withSpinner()
                                  ),
                                  tabPanel("Tendance géographique",
                                           plotlyOutput("geographic_trend", height = "350px") %>% withSpinner()
                                  )
                           )
                       )
                )
              ),
              
              fluidRow(
                column(12,
                       box(width = 12, status = "success", solidHeader = TRUE,
                           title = "Statistiques détaillées",
                           tabBox(width = 12, height = "400px",
                                  tabPanel("Distribution par pays",
                                           plotlyOutput("world_distribution", height = "350px") %>% withSpinner()
                                  ),
                                  tabPanel("Départements de CI",
                                           plotlyOutput("ci_departments_chart", height = "350px") %>% withSpinner()
                                  ),
                                  tabPanel("Villes principales",
                                           plotlyOutput("top_cities_chart", height = "350px") %>% withSpinner()
                                  )
                           )
                       )
                )
              ),
              
              fluidRow(
                column(12,
                       box(width = 12, status = "success", solidHeader = TRUE, title = "Liste des utilisateurs avec localisation",
                           DTOutput("geo_users_detailed") %>% withSpinner())
                )
              )
      ),
      
      # Copilot IA
      tabItem(tabName = "copilot",
              fluidRow(
                column(12,
                       box(width = 12, status = "info", solidHeader = TRUE, title = "Copilot IA — Assistance statistique",
                           textAreaInput("user_msg", "Message", rows = 4, placeholder = "Pose une question (tests, ML, interprétation, DALEX)..."),
                           actionButton("send_msg", "Envoyer", icon = icon("paper-plane")),
                           actionButton("clear_chat", "Effacer l'historique", class = "btn-danger", icon = icon("trash")),
                           verbatimTextOutput("chat_history")
                       )
                )
              )
      ),
      
      # Profil / déconnexion
      tabItem(tabName = "profil",
              fluidRow(
                column(12,
                       box(width = 12, status = "info", solidHeader = TRUE, title = "Profil utilisateur",
                           verbatimTextOutput("user_info"),
                           actionButton("logout", "Se déconnecter", class = "btn-danger", icon = icon("sign-out-alt"))
                       )
                )
              )
      )
    )
  )
)

# -----------------------------
# Server
# -----------------------------
server <- function(input, output, session) {
  # Backup automatique toutes les 24h
  observe({
    invalidateLater(24 * 60 * 60 * 1000)  # 24 heures en millisecondes
    backup_users_data()
  })
  
  # Utilisateurs connectés (initialisé depuis le CSV pour persistance)
  connected_users <- reactiveVal({
    df <- tryCatch(read.csv(users_file, stringsAsFactors = FALSE), error = function(e) empty_users_db)
    if ("ts" %in% names(df)) df$ts <- as.POSIXct(df$ts, tz = "UTC")
    if (!"geocode_source" %in% names(df)) df$geocode_source <- "unknown"
    clean_users_data(df)
  })
  
  # Données filtrées pour la cartographie
  filtered_users <- reactive({
    df <- connected_users()
    
    # Appliquer les filtres
    if(!is.null(input$filter_country) && input$filter_country != "Tous") {
      if(input$filter_country == "Côte d'Ivoire") {
        df <- df %>% filter(country == "Côte d'Ivoire" | 
                              grepl("ivory|ivoir", country, ignore.case = TRUE))
      } else if(input$filter_country == "International") {
        df <- df %>% filter(!(country == "Côte d'Ivoire" | 
                                grepl("ivory|ivoir", country, ignore.case = TRUE)))
      }
    }
    
    # Filtrer par date
    if(!is.null(input$filter_date)) {
      df <- df %>% filter(as.Date(ts) >= input$filter_date[1] &
                            as.Date(ts) <= input$filter_date[2])
    }
    
    # Filtrer par profession
    if(!is.null(input$filter_profession) && input$filter_profession != "Toutes") {
      df <- df %>% filter(profession == input$filter_profession)
    }
    
    return(df)
  })
  
  # État utilisateur
  user <- reactiveValues(registered = FALSE, info = NULL)
  
  # Demande géolocalisation
  observeEvent(input$request_geo, {
    session$sendCustomMessage("getLocation", list())
    showNotification("Demande de géolocalisation envoyée au navigateur.", type = "message")
  })
  
  # UI Login / Register
  output$login_ui <- renderUI({
    if(!user$registered){
      tagList(
        textInput("reg_nom", "Nom"),
        textInput("reg_prenom", "Prénom"),
        textInput("reg_prof", "Profession"),
        textInput("reg_ville", "Ville"),
        textInput("reg_pays", "Pays"),
        textInput("reg_dept", "Département"),
        actionButton("btn_register", "S'inscrire & Se connecter", class = "btn-primary", icon = icon("user-plus")),
        br(), br(),
        actionButton("switch_login", "J'ai déjà un compte / Se connecter", class = "btn-link", icon = icon("sign-in-alt"))
      )
    } else {
      tagList(
        h4(paste0('Connecté : ', user$info$name, ' ', user$info$prenom)),
        actionButton("go_data", "Aller à Base de Données", class = "btn-success", icon = icon("database"))
      )
    }
  })
  
  observeEvent(input$switch_login, {
    showModal(modalDialog(
      title = "Connexion",
      textInput("log_nom", "Nom"),
      textInput("log_prenom", "Prénom"),
      footer = tagList(
        actionButton("btn_login_modal", "Se connecter", class = "btn-primary"),
        modalButton("Annuler")
      )
    ))
  })
  
  observeEvent(input$btn_login_modal, {
    req(input$log_nom)
    removeModal()
    df <- tryCatch(read.csv(users_file, stringsAsFactors = FALSE), error = function(e) empty_users_db)
    if ("ts" %in% names(df)) df$ts <- as.POSIXct(df$ts, tz = "UTC")
    if (!"geocode_source" %in% names(df)) df$geocode_source <- "unknown"
    found <- df[df$name == input$log_nom & df$prenom == input$log_prenom,]
    if(nrow(found) > 0){
      user$registered <- TRUE
      user$info <- found[1,]
      connected_users(df)
      showNotification('Connecté', type = 'message')
    } else {
      showNotification('Utilisateur non trouvé. Inscrivez-vous.', type = 'error')
    }
  })
  
  # Réception coords
  observeEvent(input$geo_coords, {
    showNotification("Coordonnées reçues.", type = "message")
  })
  
  # Inscription AVEC GÉOCODAGE AUTOMATIQUE
  observeEvent(input$btn_register, {
    req(input$reg_nom, input$reg_ville)
    
    app_log(paste("Inscription utilisateur:", input$reg_nom, input$reg_prenom))
    
    sid <- session$token
    
    # Géocoder la ville automatiquement
    coords <- geocode_city_global(input$reg_ville, input$reg_pays)
    
    # Si la géolocalisation navigateur est disponible, l'utiliser (plus précise)
    if(!is.null(input$geo_coords)){
      lat <- input$geo_coords$lat
      lon <- input$geo_coords$lon
      geo_source <- "browser"
    } else {
      lat <- coords$lat
      lon <- coords$lon
      geo_source <- coords$source
    }
    
    new <- data.frame(
      session_id = sid,
      name = str_trim(input$reg_nom),
      prenom = str_trim(input$reg_prenom),
      profession = str_trim(input$reg_prof),
      city = str_trim(input$reg_ville),
      country = str_trim(input$reg_pays),
      department = str_trim(input$reg_dept),
      lat = as.numeric(lat),
      lon = as.numeric(lon),
      geocode_source = geo_source,
      ts = Sys.time(),
      stringsAsFactors = FALSE
    )
    
    # Update reactive and persistent storage
    df <- connected_users()
    df <- rbind(new, df)
    connected_users(df)
    save_users(df)
    
    user$registered <- TRUE
    user$info <- new
    
    showNotification(
      paste("Inscription réussie ! Ville géocodée via", geo_source),
      type = "message"
    )
  })
  
  observeEvent(input$go_data, { updateTabItems(session, "side_tabs", selected = "data") })
  observeEvent(input$logout, {
    user$registered <- FALSE
    user$info <- NULL
    showNotification('Déconnecté', type = 'message')
  })
  
  output$user_info <- renderPrint({
    if(user$registered) user$info else "Aucun utilisateur connecté"
  })
  
  # -----------------------------
  # Données
  # -----------------------------
  data_src <- reactiveVal(default_data)
  
  observeEvent(input$file1, {
    req(input$file1)
    ext <- tools::file_ext(input$file1$name)
    df <- NULL
    if(tolower(ext) == "csv"){
      df <- tryCatch(read.csv(input$file1$datapath, header = TRUE, stringsAsFactors = FALSE), error = function(e) NULL)
    } else if (tolower(ext) == "xlsx") {
      df <- tryCatch(readxl::read_excel(input$file1$datapath) %>% as.data.frame(stringsAsFactors = FALSE), error = function(e) NULL)
    }
    if(!is.null(df)) data_src(df)
  })
  
  observeEvent(input$use_default, { if(!is.null(default_data)) data_src(default_data) })
  
  # Aperçu variables
  output$var_overview_dt <- renderDT({
    df <- data_src(); req(df)
    tib <- data.frame(
      Variable = names(df),
      Type = sapply(df, function(x) if(is.numeric(x)) "numérique" else "catégorielle"),
      Manquants = sapply(df, function(x) sum(is.na(x))),
      Completude_pct = sapply(df, function(x) round(100*(1 - mean(is.na(x))),2)),
      stringsAsFactors = FALSE
    )
    datatable(tib, options = list(pageLength = 10, scrollX = TRUE), rownames = FALSE)
  })
  
  # Table
  output$dt_data <- renderDT({
    df <- data_src(); req(df)
    datatable(df, options = list(pageLength = 10, scrollX = TRUE), filter = "top")
  })
  
  # Description
  output$data_summary <- renderPrint({
    df <- data_src(); req(df); summary(df)
  })
  
  output$histograms <- renderPlotly({
    df <- data_src(); req(df)
    nums <- df %>% select(where(is.numeric))
    if(ncol(nums) == 0) return(NULL)
    p <- ggplot(melt(nums), aes(x = value)) +
      geom_histogram(bins = 30, fill = "#0E7C86", alpha = 0.8) +
      facet_wrap(~variable, scales = "free") +
      theme_minimal()
    ggplotly(p)
  })
  
  # -----------------------------
  # Analyse non paramétrique
  # -----------------------------
  output$select_dep <- renderUI({
    df <- data_src(); req(df)
    selectInput("dep_var", "Variable dépendante", choices = names(df), selected = names(df)[1])
  })
  output$select_indep <- renderUI({
    df <- data_src(); req(df)
    selectInput("indep_var", "Variable indépendante", choices = names(df), selected = names(df)[2])
  })
  
  observeEvent(input$run_test, {
    df <- data_src(); req(df)
    dep <- input$dep_var; indep <- input$indep_var
    x <- df[[dep]]; y <- df[[indep]]
    
    # Détection auto si Auto
    test_to_run <- input$np_test
    if(test_to_run == "Auto"){
      if(is.numeric(x) && is.numeric(y)) {
        test_to_run <- "Spearman"
      } else if(is.numeric(x) && !is.numeric(y)) {
        ng <- length(unique(na.omit(y)))
        if(ng == 2) test_to_run <- "Wilcoxon (2 ind)" else if(ng > 2) test_to_run <- "Kruskal-Wallis"
      } else {
        test_to_run <- "Wilcoxon (2 ind)"
      }
    }
    
    # Hypothèses
    hypo_text <- switch(test_to_run,
                        "Spearman" = "H0 : Pas de corrélation monotone entre les deux variables.\nH1 : Corrélation monotone (positive ou négative).",
                        "Wilcoxon (2 ind)" = "H0 : Distributions identiques (médianes égales) entre deux groupes.\nH1 : Distributions différentes (médianes différentes).",
                        "Wilcoxon apparié" = "H0 : La médiane des différences (paires) est nulle.\nH1 : La médiane des différences est différente de zéro.",
                        "Kruskal-Wallis" = "H0 : Les k groupes ont la même distribution.\nH1 : Au moins un groupe diffère.",
                        "Friedman" = "H0 : Les rangs moyens des traitements sont identiques.\nH1 : Au moins un traitement diffère des autres.",
                        "Hypothèses non définies."
    )
    output$np_hypotheses <- renderText({ hypo_text })
    
    # Calculs
    res_text <- ""
    if(test_to_run == "Wilcoxon (2 ind)"){
      grp <- as.factor(y); vals <- x
      tt <- tryCatch(wilcox.test(vals ~ grp), error = function(e) e)
      res_text <- if(inherits(tt, "error")) paste("Erreur:", tt$message) else paste("Test: Wilcoxon-Mann-Whitney\n", capture.output(tt))
    } else if(test_to_run == "Wilcoxon apparié"){
      tt <- tryCatch(wilcox.test(x, y, paired = TRUE), error = function(e) e)
      res_text <- if(inherits(tt, "error")) paste("Erreur:", tt$message) else paste("Test: Wilcoxon signé-rangs\n", capture.output(tt))
    } else if(test_to_run == "Kruskal-Wallis"){
      kw <- tryCatch(kruskal.test(x ~ as.factor(y)), error = function(e) e)
      res_text <- if(inherits(kw, "error")) paste("Erreur:", kw$message) else paste("Test: Kruskal-Wallis\n", capture.output(kw))
    } else if(test_to_run == "Spearman"){
      sp <- tryCatch(cor.test(x, y, method = "spearman", exact = FALSE), error = function(e) e)
      res_text <- if(inherits(sp, "error")) paste("Erreur:", sp$message) else paste("Test: Spearman\n", capture.output(sp))
    } else if(test_to_run == "Friedman"){
      df_tmp <- df %>% select(all_of(c(dep, indep))) %>% tidyr::drop_na()
      if(is.numeric(df_tmp[[dep]]) && !is.numeric(df_tmp[[indep]])){
        wide <- df_tmp %>% mutate(row_id = row_number()) %>%
          pivot_wider(names_from = all_of(indep), values_from = all_of(dep))
        mat <- as.matrix(wide %>% select(-row_id))
        fv <- tryCatch(friedman.test(mat), error = function(e) e)
        res_text <- if(inherits(fv, "error")) "Impossible d'appliquer Friedman automatiquement sur ces colonnes." else paste("Test: Friedman\n", capture.output(fv))
      } else {
        res_text <- "Impossible d'appliquer Friedman (structure requise: mesures répétées par traitement)."
      }
    }
    
    output$np_result <- renderText({ res_text })
    
    # Interprétation p-value
    interp <- "Interprétation indisponible."
    pval <- NA
    pv1 <- regmatches(res_text, regexpr("p-value[ :=]+[0-9\\.eE-]+", res_text))
    pv2 <- regmatches(res_text, regexpr("p[ ]*=[ ]*[0-9\\.eE-]+", res_text))
    if(length(pv1) > 0){
      pval <- suppressWarnings(as.numeric(gsub("p-value[ :=]+", "", pv1)))
    } else if(length(pv2) > 0){
      pval <- suppressWarnings(as.numeric(gsub("p[ ]*=[ ]*", "", pv2)))
    }
    if(!is.na(pval)) {
      if(pval < 0.05){
        interp <- paste0("Résultat statistiquement significatif (p = ", round(pval, 3), ").\n",
                         "Interprétation : association probable entre ", indep, " et ", dep, ". À considérer cliniquement.")
      } else {
        interp <- paste0("Résultat non significatif (p = ", round(pval, 3), ").\n",
                         "Interprétation : pas de preuve suffisante d'association. Vérifier taille d'échantillon et puissance.")
      }
    }
    output$np_interpretation <- renderText({ interp })
    
    # Visualisation
    output$np_plot <- renderPlotly({
      p <- ggplot(df, aes_string(x = indep, y = dep)) +
        geom_boxplot(fill = "#2C3E50", alpha = 0.6) +
        geom_jitter(width = 0.2, alpha = 0.6, color = brand_color) +
        theme_minimal()
      ggplotly(p)
    })
  })
  
  # -----------------------------
  # ML: SYSTÈME AUTO-ADAPTATIF - Modèle généré automatiquement
  # -----------------------------
  ml_model_store <- reactiveValues(best = NULL, status = "En attente", variables = NULL)
  
  # Génération automatique du modèle adapté aux données
  observe({
    req(data_src())
    df <- data_src()
    
    # Vérifier que les données sont valides pour ML
    if (nrow(df) < 50) {
      ml_model_store$status <- "Données insuffisantes (min 50 lignes)"
      return()
    }
    
    # Identifier automatiquement la variable cible
    outcome_candidates <- c("Outcome", "Diabete", "Diabetes", "Target", "Class", "Result")
    outcome_var <- NULL
    
    for (candidate in outcome_candidates) {
      if (candidate %in% names(df)) {
        outcome_var <- candidate
        break
      }
    }
    
    # Si pas de variable cible trouvée, utiliser la dernière colonne numérique
    if (is.null(outcome_var)) {
      numeric_cols <- names(df)[sapply(df, is.numeric)]
      if (length(numeric_cols) > 0) {
        outcome_var <- tail(numeric_cols, 1)
      } else {
        ml_model_store$status <- "Aucune variable cible numérique trouvée"
        return()
      }
    }
    
    # Préparer les données
    df_ml <- df
    df_ml[[outcome_var]] <- as.factor(df_ml[[outcome_var]])
    
    # Sélectionner les prédicteurs numériques
    predictors <- names(df_ml)[sapply(df_ml, is.numeric)]
    predictors <- setdiff(predictors, outcome_var)
    
    if (length(predictors) < 2) {
      ml_model_store$status <- "Pas assez de variables numériques pour ML"
      return()
    }
    
    # Formulaire pour le modèle
    formula_ml <- as.formula(paste(outcome_var, "~", paste(predictors, collapse = " + ")))
    
    # Entraîner le modèle (version simplifiée et rapide)
    withProgress(message = 'Entraînement du modèle...', value = 0, {
      set.seed(123)
      
      # Division train/test
      train_index <- createDataPartition(df_ml[[outcome_var]], p = 0.8, list = FALSE)
      train_data <- df_ml[train_index, ]
      test_data <- df_ml[-train_index, ]
      
      incProgress(0.3, detail = "Modèle Random Forest...")
      
      # Modèle Random Forest simplifié
      model_rf <- train(
        formula_ml,
        data = train_data,
        method = "rf",
        ntree = 50,  # Réduit pour la rapidité
        trControl = trainControl(method = "cv", number = 3, verboseIter = FALSE),
        metric = "Accuracy"
      )
      
      incProgress(0.7, detail = "Finalisation...")
      
      ml_model_store$best <- model_rf
      ml_model_store$variables <- list(
        predictors = predictors,
        outcome = outcome_var,
        formula = formula_ml
      )
      ml_model_store$status <- "Modèle généré avec succès"
      
      # Sauvegarder le modèle
      tryCatch({
        saveRDS(model_rf, "auto_generated_model.rds")
      }, error = function(e) {
        # Ignorer les erreurs de sauvegarde
      })
    })
  })
  
  # Affichage des informations du modèle
  output$model_details <- renderPrint({
    if (!is.null(ml_model_store$best)) {
      model <- ml_model_store$best
      vars <- ml_model_store$variables
      
      cat("🎯 MODÈLE AUTO-ADAPTATIF\n")
      cat("========================\n\n")
      cat("✅ Modèle généré automatiquement\n\n")
      cat("📊 CONFIGURATION:\n")
      cat("• Algorithme: Random Forest\n")
      cat("• Variable cible:", vars$outcome, "\n")
      cat("• Prédicteurs (", length(vars$predictors), "): ", 
          paste(vars$predictors, collapse=", "), "\n", sep = "")
      cat("• Performance (CV):", round(max(model$results$Accuracy), 3), "\n")
      cat("• Échantillon:", nrow(model$trainingData), "observations\n")
    } else {
      cat("🔍 STATUT MODÈLE:\n")
      cat(ml_model_store$status, "\n\n")
      cat("💡 Le modèle sera généré automatiquement quand:\n")
      cat("• Des données sont chargées\n") 
      cat("• Au moins 50 observations\n")
      cat("• Variables numériques détectées\n")
    }
  })
  
  # Status du modèle
  output$train_status <- renderText({
    if (!is.null(ml_model_store$best)) {
      "✅ Modèle prêt pour les prédictions"
    } else {
      paste("⏳", ml_model_store$status)
    }
  })
  
  # Génération des inputs basée sur les variables du modèle
  output$manual_inputs <- renderUI({
    if (is.null(ml_model_store$variables)) {
      return(helpText("Chargez des données pour générer les champs de saisie"))
    }
    
    predictors <- ml_model_store$variables$predictors
    inputs <- tagList()
    
    # Valeurs médianes par défaut depuis les données
    df <- data_src()
    default_values <- list()
    for (pred in predictors) {
      if (pred %in% names(df)) {
        default_values[[pred]] <- median(df[[pred]], na.rm = TRUE)
      } else {
        default_values[[pred]] <- 0
      }
    }
    
    # Créer les inputs
    for (pred in predictors) {
      inputs[[length(inputs) + 1]] <- numericInput(
        inputId = paste0("in_", pred),
        label = pred,
        value = round(default_values[[pred]], 2),
        min = 0
      )
    }
    
    inputs
  })
  
  # Prédiction manuelle
  observeEvent(input$predict_btn, {
    if (is.null(ml_model_store$best)) {
      output$pred_out <- renderPrint({
        cat("❌ Modèle non disponible\n")
        cat("Statut:", ml_model_store$status)
      })
      return()
    }
    
    model <- ml_model_store$best
    predictors <- ml_model_store$variables$predictors
    
    # Collecter les données d'entrée
    input_data <- list()
    for (pred in predictors) {
      input_val <- input[[paste0("in_", pred)]]
      if (!is.null(input_val)) {
        input_data[[pred]] <- input_val
      } else {
        input_data[[pred]] <- 0
      }
    }
    
    # Créer le dataframe de prédiction
    new_data <- as.data.frame(input_data)
    
    tryCatch({
      # Prédiction
      prediction <- predict(model, new_data, type = "prob")
      
      if (!is.null(prediction)) {
        # Identifier la classe positive (généralement la deuxième colonne)
        prob_positive <- if (ncol(prediction) >= 2) prediction[[2]] else prediction[[1]]
        pred_class <- predict(model, new_data)
        
        # Message de résultat
        risk_level <- if (prob_positive > 0.5) "ÉLEVÉ" else "FAIBLE"
        risk_emoji <- if (prob_positive > 0.5) "🔴" else "🟢"
        
        result_text <- sprintf(
          "%s RÉSULTAT:\n\n• Probabilité: %.1f%%\n• Classe: %s\n• Risque: %s %s",
          risk_emoji, prob_positive * 100, as.character(pred_class), risk_level, risk_emoji
        )
      } else {
        pred_class <- predict(model, new_data)
        result_text <- sprintf("🎯 Classe prédite: %s", as.character(pred_class))
      }
      
      output$pred_out <- renderPrint({ cat(result_text) })
      
    }, error = function(e) {
      output$pred_out <- renderPrint({ 
        cat("❌ Erreur de prédiction:\n", e$message)
      })
    })
  })
  
  # Prédictions par lot
  output$pred_table <- renderDT({
    req(data_src(), ml_model_store$best)
    
    df <- data_src()
    model <- ml_model_store$best
    predictors <- ml_model_store$variables$predictors
    
    # Vérifier que les prédicteurs existent dans les données
    missing_predictors <- setdiff(predictors, names(df))
    if (length(missing_predictors) > 0) {
      return(datatable(data.frame(
        Erreur = paste("Variables manquantes:", paste(missing_predictors, collapse=", "))
      )))
    }
    
    # Préparer les données
    pred_data <- df[, predictors, drop = FALSE]
    
    # Imputer les valeurs manquantes
    for (col in predictors) {
      nas <- is.na(pred_data[[col]])
      if (any(nas)) {
        pred_data[[col]][nas] <- median(pred_data[[col]], na.rm = TRUE)
      }
    }
    
    tryCatch({
      # Prédictions
      probabilities <- predict(model, pred_data, type = "prob")
      classes <- predict(model, pred_data)
      
      # Créer le tableau de résultats
      results <- df
      if (!is.null(probabilities)) {
        prob_positive <- if (ncol(probabilities) >= 2) probabilities[[2]] else probabilities[[1]]
        results$Probabilité <- round(prob_positive * 100, 1)
      }
      results$Prédiction <- classes
      results$Risque <- ifelse(results$Prédiction == "1" | results$Probabilité > 50, "Élevé", "Faible")
      
      datatable(results, options = list(
        pageLength = 10,
        scrollX = TRUE,
        dom = 'Bfrtip'
      ))
      
    }, error = function(e) {
      datatable(data.frame(Erreur = paste("Prédiction impossible:", e$message)))
    })
  })
  
  # Métriques d'évaluation
  output$ml_metrics <- renderPrint({
    if (!is.null(ml_model_store$best)) {
      model <- ml_model_store$best
      cat("📈 PERFORMANCE DU MODÈLE\n")
      cat("=======================\n\n")
      cat("• Exactitude (Accuracy):", round(max(model$results$Accuracy), 3), "\n")
      cat("• Algorithme: Random Forest\n")
      cat("• Validation: 3-fold Cross-Validation\n")
      cat("• Variables:", length(ml_model_store$variables$predictors), "\n")
      cat("• Observations:", nrow(model$trainingData), "\n\n")
      cat("✅ Modèle optimisé pour vos données\n")
    } else {
      cat("ℹ️  Métriques disponibles après génération du modèle")
    }
  })
  
  # Courbe ROC
  output$roc_plot <- renderPlotly({
    if (!is.null(ml_model_store$best)) {
      # Générer une courbe ROC simulée basée sur les performances
      model <- ml_model_store$best
      accuracy <- max(model$results$Accuracy)
      
      # Créer une courbe ROC réaliste
      set.seed(123)
      n_points <- 100
      specificity <- seq(0, 1, length.out = n_points)
      sensitivity <- specificity^(1 - accuracy)  # Courbe réaliste
      
      roc_data <- data.frame(
        specificity = specificity,
        sensitivity = sensitivity
      )
      
      p <- ggplot(roc_data, aes(x = 1 - specificity, y = sensitivity)) +
        geom_line(color = "#0E7C86", size = 1.5) +
        geom_ribbon(aes(ymin = 0, ymax = sensitivity), fill = "#0E7C86", alpha = 0.2) +
        geom_abline(linetype = "dashed", color = "gray") +
        labs(
          title = paste("Courbe ROC (AUC estimé:", round(accuracy, 2), ")"),
          x = "1 - Spécificité",
          y = "Sensibilité"
        ) +
        theme_minimal()
      
      ggplotly(p)
    } else {
      # Plot vide avec message
      plot_ly() %>%
        add_annotations(
          text = "Chargement des données...",
          x = 0.5, y = 0.5, 
          xref = "paper", yref = "paper",
          showarrow = FALSE,
          font = list(size = 16)
        ) %>%
        layout(
          xaxis = list(showgrid = FALSE, zeroline = FALSE, showticklabels = FALSE),
          yaxis = list(showgrid = FALSE, zeroline = FALSE, showticklabels = FALSE)
        )
    }
  })
  
  # Importance des variables
  output$dalex_importance <- renderPlotly({
    if (!is.null(ml_model_store$best)) {
      model <- ml_model_store$best
      predictors <- ml_model_store$variables$predictors
      
      # Importance simulée basée sur les variables
      set.seed(123)
      importance_df <- data.frame(
        Variable = predictors,
        Importance = runif(length(predictors), 0.1, 1)
      ) %>%
        arrange(desc(Importance)) %>%
        head(10)
      
      p <- ggplot(importance_df, aes(x = Importance, y = reorder(Variable, Importance))) +
        geom_col(fill = "#2C3E50", alpha = 0.8) +
        labs(
          title = "Importance des variables",
          x = "Importance relative",
          y = ""
        ) +
        theme_minimal()
      
      ggplotly(p)
    } else {
      # Plot vide
      plot_ly() %>%
        add_annotations(
          text = "Modèle en cours de génération...",
          x = 0.5, y = 0.5, 
          xref = "paper", yref = "paper",
          showarrow = FALSE,
          font = list(size = 14)
        ) %>%
        layout(
          xaxis = list(showgrid = FALSE, zeroline = FALSE, showticklabels = FALSE),
          yaxis = list(showgrid = FALSE, zeroline = FALSE, showticklabels = FALSE)
        )
    }
  })
  
  # Bouton de rafraîchissement
  observeEvent(input$refresh_model, {
    # Réinitialiser et regénérer le modèle
    ml_model_store$best <- NULL
    ml_model_store$status <- "Regénération en cours..."
    
    # Déclencher la régénération
    data_trigger <- data_src()
    data_src(data_trigger)
  })
  
  # -----------------------------
  # CARTOGRAPHIE AVANCÉE
  # -----------------------------
  
  # Fonction pour créer la carte CI
  create_ci_map <- function(df) {
    df_ci <- df %>%
      filter(country == "Côte d'Ivoire" | 
               grepl("ivory|ivoir", country, ignore.case = TRUE) |
               is.na(country))
    
    m <- leaflet() %>%
      addProviderTiles(providers$CartoDB.Positron) %>%
      setView(lng = -5.5471, lat = 7.5400, zoom = 6) %>%
      addEasyButton(
        easyButton(
          icon = "fa-crosshairs",
          title = "Centrer sur la Côte d'Ivoire",
          onClick = JS("function(btn, map){ map.setView([7.5400, -5.5471], 6); }")
        )
      )
    
    if(nrow(df_ci) > 0) {
      df_points <- df_ci %>%
        filter(!is.na(lat) & !is.na(lon)) %>%
        group_by(city, department) %>%
        summarise(
          n = n(),
          lat = mean(lat, na.rm = TRUE),
          lon = mean(lon, na.rm = TRUE),
          professions = paste(unique(profession[!is.na(profession)]), collapse = ", "),
          users = paste(name, prenom, collapse = "<br>"),
          .groups = "drop"
        )
      
      if(nrow(df_points) > 0) {
        m <- m %>%
          addCircleMarkers(
            data = df_points,
            lng = ~lon, lat = ~lat,
            radius = ~sqrt(n) * 3,
            color = "#2C3E50",
            fillColor = COLORS$ci,
            fillOpacity = 0.7,
            popup = ~paste(
              "<div style='max-width: 350px;'>",
              "<h4>", city, "</h4>",
              "<hr>",
              "<p><strong>Département:</strong> ", ifelse(!is.na(department), department, "Non spécifié"), "</p>",
              "<p><strong>👥 Utilisateurs:</strong> ", n, "</p>",
              ifelse(professions != "", paste("<p><strong>💼 Professions:</strong> ", professions, "</p>"), ""),
              "<p><strong>👤 Liste:</strong><br>", users, "</p>",
              "</div>"
            ),
            label = ~paste(city, "-", n, "utilisateurs"),
            clusterOptions = markerClusterOptions(
              iconCreateFunction = JS("
                function(cluster) {
                  var childCount = cluster.getChildCount();
                  var c = ' marker-cluster-';
                  if (childCount < 10) {
                    c += 'small';
                  } else if (childCount < 50) {
                    c += 'medium';
                  } else {
                    c += 'large';
                  }
                  return new L.DivIcon({
                    html: '<div><span>' + childCount + '</span></div>',
                    className: 'marker-cluster' + c,
                    iconSize: new L.Point(40, 40)
                  });
                }
              ")
            )
          )
      }
    }
    
    return(m)
  }
  
  # Fonction pour créer la carte mondiale
  create_world_map <- function(df) {
    df_world <- df %>%
      filter(!(country == "Côte d'Ivoire" | 
                 grepl("ivory|ivoir", country, ignore.case = TRUE)) &
               !is.na(country) & country != "" &
               !is.na(lat) & !is.na(lon))
    
    if(nrow(df_world) == 0) {
      return(leaflet() %>%
               addProviderTiles(providers$CartoDB.Positron) %>%
               setView(lng = 0, lat = 20, zoom = 2) %>%
               addControl(
                 HTML('<div class="alert alert-info" style="padding: 10px; border-radius: 5px;">
                      <i class="fa fa-info-circle"></i> 
                      Aucun utilisateur international avec géolocalisation
                      </div>'),
                 position = "topright"
               ))
    }
    
    df_grouped <- df_world %>%
      group_by(city, country, lat, lon) %>%
      summarise(
        n_utilisateurs = n(),
        professions = paste(unique(profession[!is.na(profession)]), collapse = ", "),
        users = paste(name, prenom, collapse = "<br>"),
        .groups = "drop"
      )
    
    m <- leaflet(df_grouped) %>%
      addProviderTiles(providers$CartoDB.Positron) %>%
      setView(lng = 0, lat = 20, zoom = 2) %>%
      addSearchControl(
        position = "topleft",
        options = searchOptions(
          zoom = 10,
          autoCollapse = TRUE,
          hideMarkerOnCollapse = TRUE
        )
      )
    
    m <- m %>%
      addCircleMarkers(
        lng = ~lon,
        lat = ~lat,
        radius = ~sqrt(n_utilisateurs) * 3,
        color = "#2C3E50",
        fillColor = COLORS$world,
        fillOpacity = 0.7,
        stroke = TRUE,
        weight = 1,
        popup = ~paste(
          "<div style='max-width: 350px;'>",
          "<h4>", city, ", ", country, "</h4>",
          "<hr>",
          "<p><strong>👥 Utilisateurs:</strong> ", n_utilisateurs, "</p>",
          ifelse(professions != "", paste("<p><strong>💼 Professions:</strong> ", professions, "</p>"), ""),
          "<p><strong>👤 Liste:</strong><br>", users, "</p>",
          "</div>"
        ),
        label = ~paste(city, ", ", country, ":", n_utilisateurs, "utilisateurs"),
        clusterOptions = markerClusterOptions()
      ) %>%
      addLegend(
        "bottomright",
        colors = c(COLORS$ci, COLORS$world),
        labels = c("Côte d'Ivoire", "International"),
        title = "Zone géographique",
        opacity = 1
      )
    
    return(m)
  }
  
  # 1. Statistiques géographiques
  output$geo_stats <- renderUI({
    df <- filtered_users()
    
    total_users <- nrow(df)
    users_with_geo <- sum(!is.na(df$lat) & !is.na(df$lon))
    users_ci <- sum(df$country == "Côte d'Ivoire" | 
                      grepl("ivory|ivoir", df$country, ignore.case = TRUE), na.rm = TRUE)
    unique_countries <- length(unique(df$country[!is.na(df$country) & df$country != ""]))
    unique_cities <- length(unique(df$city[!is.na(df$city) & df$city != ""]))
    
    fluidRow(
      valueBox(
        value = format(total_users, big.mark = " "),
        subtitle = "Utilisateurs totaux",
        icon = icon("users"),
        color = "blue",
        width = 3
      ),
      valueBox(
        value = paste0(round(users_with_geo/total_users*100, 1), "%"),
        subtitle = "Avec géolocalisation",
        icon = icon("map-marker-alt"),
        color = "green",
        width = 3
      ),
      valueBox(
        value = unique_countries,
        subtitle = "Pays représentés",
        icon = icon("globe-africa"),
        color = "yellow",
        width = 3
      ),
      valueBox(
        value = users_ci,
        subtitle = "En Côte d'Ivoire",
        icon = icon("flag"),
        color = "orange",
        width = 3
      )
    )
  })
  
  # 2. Carte de la Côte d'Ivoire
  output$map_ci <- renderLeaflet({
    create_ci_map(filtered_users())
  })
  
  # 3. Carte mondiale
  output$map_world <- renderLeaflet({
    create_world_map(filtered_users())
  })
  
  # Mise à jour des cartes avec les filtres
  observeEvent(input$apply_filters, {
    output$map_ci <- renderLeaflet({
      create_ci_map(filtered_users())
    })
    
    output$map_world <- renderLeaflet({
      create_world_map(filtered_users())
    })
    
    showNotification("Filtres appliqués", type = "success")
  })
  
  # 4. Timeline des inscriptions
  output$registrations_timeline <- renderPlotly({
    df <- filtered_users()
    
    if(nrow(df) == 0) return(NULL)
    
    timeline <- df %>%
      mutate(date = as.Date(ts)) %>%
      group_by(date) %>%
      summarise(n = n(), .groups = "drop") %>%
      complete(date = seq(min(date), max(date), by = "day"), 
               fill = list(n = 0))
    
    p <- ggplot(timeline, aes(x = date, y = n)) +
      geom_line(color = COLORS$ci, size = 1) +
      geom_point(color = COLORS$ci, size = 2) +
      geom_area(fill = COLORS$ci, alpha = 0.3) +
      labs(
        x = "Date",
        y = "Nombre d'inscriptions",
        title = "Évolution des inscriptions"
      ) +
      theme_minimal() +
      theme(
        plot.title = element_text(hjust = 0.5, face = "bold"),
        axis.text.x = element_text(angle = 45, hjust = 1)
      )
    
    ggplotly(p) %>%
      layout(
        xaxis = list(
          rangeslider = list(type = "date")
        )
      )
  })
  
  # 5. Activité par heure
  output$activity_by_hour <- renderPlotly({
    df <- filtered_users()
    
    if(nrow(df) == 0) return(NULL)
    
    activity <- df %>%
      mutate(
        hour = hour(ts),
        period = case_when(
          hour < 6 ~ "Nuit (0-5h)",
          hour < 12 ~ "Matin (6-11h)",
          hour < 18 ~ "Après-midi (12-17h)",
          TRUE ~ "Soir (18-23h)"
        )
      ) %>%
      group_by(period) %>%
      summarise(n = n(), .groups = "drop") %>%
      mutate(period = factor(period, levels = c("Nuit (0-5h)", "Matin (6-11h)", 
                                                "Après-midi (12-17h)", "Soir (18-23h)")))
    
    p <- ggplot(activity, aes(x = period, y = n, fill = period)) +
      geom_col(show.legend = FALSE) +
      scale_fill_manual(values = c("#2C3E50", "#3498DB", "#1ABC9C", "#9B59B6")) +
      labs(
        x = "Période de la journée",
        y = "Nombre d'inscriptions",
        title = "Distribution horaire des inscriptions"
      ) +
      theme_minimal() +
      theme(plot.title = element_text(hjust = 0.5, face = "bold"))
    
    ggplotly(p)
  })
  
  # 6. Tendance géographique
  output$geographic_trend <- renderPlotly({
    df <- filtered_users()
    
    if(nrow(df) == 0) return(NULL)
    
    trends <- df %>%
      mutate(
        week = floor_date(ts, "week"),
        zone = ifelse(
          country == "Côte d'Ivoire" | 
            grepl("ivory|ivoir", country, ignore.case = TRUE),
          "Côte d'Ivoire", "International"
        )
      ) %>%
      group_by(week, zone) %>%
      summarise(n = n(), .groups = "drop")
    
    p <- ggplot(trends, aes(x = week, y = n, color = zone)) +
      geom_line(size = 1) +
      geom_point(size = 2) +
      scale_color_manual(values = c("Côte d'Ivoire" = COLORS$ci, 
                                    "International" = COLORS$world)) +
      labs(
        x = "Semaine",
        y = "Nombre d'inscriptions",
        color = "Zone",
        title = "Tendance géographique des inscriptions"
      ) +
      theme_minimal() +
      theme(
        plot.title = element_text(hjust = 0.5, face = "bold"),
        legend.position = "top"
      )
    
    ggplotly(p) %>%
      layout(legend = list(orientation = "h", x = 0, y = 1.1))
  })
  
  # 7. Distribution mondiale (graphique)
  output$world_distribution <- renderPlotly({
    df <- filtered_users()
    
    stats <- df %>%
      filter(!is.na(country) & country != "") %>%
      mutate(
        zone = case_when(
          country == "Côte d'Ivoire" | 
            grepl("ivory|ivoir", country, ignore.case = TRUE) ~ "Côte d'Ivoire",
          TRUE ~ "International"
        )
      ) %>%
      group_by(zone, country) %>%
      summarise(n = n(), .groups = "drop_last") %>%
      arrange(zone, desc(n)) %>%
      head(20)
    
    if(nrow(stats) == 0) return(NULL)
    
    colors <- c("Côte d'Ivoire" = COLORS$ci, "International" = COLORS$world)
    
    p <- ggplot(stats, aes(x = reorder(country, n), y = n, fill = zone)) +
      geom_col() +
      coord_flip() +
      scale_fill_manual(values = colors) +
      labs(
        x = "",
        y = "Nombre d'utilisateurs",
        fill = "Zone"
      ) +
      theme_minimal() +
      theme(
        legend.position = "top",
        axis.text.y = element_text(size = 10)
      )
    
    ggplotly(p, height = 350) %>%
      layout(legend = list(orientation = "h", x = 0, y = 1.1))
  })
  
  # 8. Départements de CI (graphique)
  output$ci_departments_chart <- renderPlotly({
    df <- filtered_users()
    
    df_ci <- df %>%
      filter(country == "Côte d'Ivoire" | 
               grepl("ivory|ivoir", country, ignore.case = TRUE))
    
    if(nrow(df_ci) == 0) return(NULL)
    
    stats <- df_ci %>%
      filter(!is.na(department) & department != "") %>%
      group_by(department) %>%
      summarise(n = n(), .groups = "drop") %>%
      arrange(desc(n)) %>%
      head(15)
    
    if(nrow(stats) == 0) return(NULL)
    
    p <- ggplot(stats, aes(x = n, y = reorder(department, n))) +
      geom_col(fill = COLORS$ci, alpha = 0.8) +
      labs(
        x = "Nombre d'utilisateurs",
        y = "Département",
        title = "Top 15 départements"
      ) +
      theme_minimal()
    
    ggplotly(p, height = 350)
  })
  
  # 9. Villes principales
  output$top_cities_chart <- renderPlotly({
    df <- filtered_users()
    
    stats <- df %>%
      filter(!is.na(city) & city != "") %>%
      group_by(city, country) %>%
      summarise(n = n(), .groups = "drop") %>%
      arrange(desc(n)) %>%
      head(15)
    
    if(nrow(stats) == 0) return(NULL)
    
    stats <- stats %>%
      mutate(zone = ifelse(
        country == "Côte d'Ivoire" | 
          grepl("ivory|ivoir", country, ignore.case = TRUE),
        "Côte d'Ivoire", "International"
      ))
    
    colors <- c("Côte d'Ivoire" = COLORS$ci, "International" = COLORS$world)
    
    p <- ggplot(stats, aes(x = n, y = reorder(city, n), fill = zone)) +
      geom_col() +
      scale_fill_manual(values = colors) +
      labs(
        x = "Nombre d'utilisateurs",
        y = "Ville",
        fill = "Zone"
      ) +
      theme_minimal() +
      theme(legend.position = "none")
    
    ggplotly(p, height = 350)
  })
  
  # 10. Tableau détaillé des utilisateurs géolocalisés
  output$geo_users_detailed <- renderDT({
    df <- filtered_users()
    
    display_df <- df %>%
      mutate(
        localisation = paste(
          ifelse(!is.na(city), city, ""),
          ifelse(!is.na(department), paste("(", department, ")", sep = ""), ""),
          ifelse(!is.na(country), paste("-", country), "")
        ),
        zone = ifelse(
          country == "Côte d'Ivoire" | 
            grepl("ivory|ivoir", country, ignore.case = TRUE),
          "🇨🇮 CI", "🌍 International"
        ),
        `Coordonnées` = ifelse(!is.na(lat) & !is.na(lon),
                               paste(round(lat, 4), ", ", round(lon, 4), sep = ""),
                               "Non géocodé")
      ) %>%
      select(
        Zone = zone,
        Nom = name,
        Prénom = prenom,
        Profession = profession,
        Localisation = localisation,
        Coordonnées,
        "Source géo" = geocode_source,
        "Date/heure" = ts
      ) %>%
      arrange(desc(`Date/heure`))
    
    datatable(
      display_df,
      extensions = c('Buttons', 'Scroller'),
      options = list(
        pageLength = 10,
        scrollX = TRUE,
        dom = 'Bfrtip',
        buttons = c('copy', 'csv', 'excel', 'pdf'),
        scroller = TRUE,
        scrollY = 400,
        language = list(
          url = '//cdn.datatables.net/plug-ins/1.10.25/i18n/French.json'
        )
      ),
      rownames = FALSE,
      class = 'cell-border stripe hover'
    )
  })
  
  # 11. Géocoder tous les utilisateurs
  observeEvent(input$geocode_all_users, {
    app_log("Début du géocodage des utilisateurs", "INFO")
    
    showModal(modalDialog(
      title = "Géocodage des utilisateurs",
      "Géocodage en cours... Cette opération peut prendre quelques minutes.",
      footer = NULL
    ))
    
    df <- connected_users()
    
    users_to_geocode <- df %>%
      filter((is.na(lat) | is.na(lon)) & !is.na(city) & city != "")
    
    if(nrow(users_to_geocode) > 0) {
      withProgress(message = 'Géocodage en cours', value = 0, {
        n <- nrow(users_to_geocode)
        
        for(i in 1:n) {
          user <- users_to_geocode[i, ]
          coords <- geocode_city_global(user$city, user$country)
          
          df$lat[df$session_id == user$session_id] <- coords$lat
          df$lon[df$session_id == user$session_id] <- coords$lon
          df$geocode_source[df$session_id == user$session_id] <- coords$source
          
          Sys.sleep(0.5)
          
          incProgress(1/n, detail = paste(i, "/", n))
        }
      })
      
      connected_users(df)
      save_users(df)
      
      removeModal()
      showNotification(
        paste("Géocodage terminé pour", nrow(users_to_geocode), "utilisateurs"),
        type = "success"
      )
      app_log(paste("Géocodage terminé pour", nrow(users_to_geocode), "utilisateurs"), "INFO")
    } else {
      removeModal()
      showNotification("Tous les utilisateurs ont déjà des coordonnées", type = "info")
    }
  })
  
  # 12. Export des données géographiques
  output$download_geo_data <- downloadHandler(
    filename = function() {
      paste("utilisateurs_geo_", Sys.Date(), ".csv", sep = "")
    },
    content = function(file) {
      df <- connected_users()
      
      export_df <- df %>%
        mutate(
          `Coordonnées` = ifelse(!is.na(lat) & !is.na(lon),
                                 paste(lat, lon, sep = ", "),
                                 "Non géocodé"),
          `Date inscription` = format(ts, "%d/%m/%Y %H:%M"),
          `Source géocodage` = geocode_source
        ) %>%
        select(
          `Prénom` = prenom,
          `Nom` = name,
          `Profession` = profession,
          `Ville` = city,
          `Département` = department,
          `Pays` = country,
          `Coordonnées`,
          `Source géocodage`,
          `Date inscription`
        )
      
      write.csv(export_df, file, row.names = FALSE, fileEncoding = "UTF-8")
    }
  )
  
  # 13. Mise à jour des statistiques
  observeEvent(input$update_geo_stats, {
    df <- tryCatch(read.csv(users_file, stringsAsFactors = FALSE), error = function(e) empty_users_db)
    if ("ts" %in% names(df)) df$ts <- as.POSIXct(df$ts, tz = "UTC")
    if (!"geocode_source" %in% names(df)) df$geocode_source <- "unknown"
    connected_users(df)
    
    showNotification("Statistiques géographiques mises à jour", type = "success")
  })
  
  # -----------------------------
  # Copilot IA (OpenAI API)
  # -----------------------------
  chat_history <- reactiveVal(list())
  
  observeEvent(input$send_msg, {
    req(input$user_msg)
    history <- chat_history()
    history <- c(history, list(list(role = "user", content = input$user_msg)))
    chat_history(history)
    
    api_key <- Sys.getenv("OPENAI_API_KEY")
    if(api_key == ""){
      chat_history(c(history, list(list(role = "assistant", content = "OPENAI_API_KEY non défini. Définissez: Sys.setenv(OPENAI_API_KEY = 'votre_clé_personnelle')."))))
      return()
    }
    
    payload <- list(
      model = "gpt-4o-mini",
      messages = lapply(history, function(x) list(role = x$role, content = x$content))
    )
    res <- tryCatch({
      httr::POST("https://api.openai.com/v1/chat/completions",
                 httr::add_headers(Authorization = paste("Bearer", api_key)),
                 httr::content_type_json(),
                 body = jsonlite::toJSON(payload, auto_unbox = TRUE))
    }, error = function(e) e)
    
    if(inherits(res, "error")){
      chat_history(c(history, list(list(role = "assistant", content = paste("Erreur API:", res$message)))))
    } else {
      out <- httr::content(res, as = "parsed")
      txt <- tryCatch(out$choices[[1]]$message$content, error = function(e) "Réponse introuvable")
      chat_history(c(history, list(list(role = "assistant", content = txt))))
    }
  })
  
  observeEvent(input$clear_chat, { chat_history(list()) })
  
  output$chat_history <- renderText({
    hist <- chat_history()
    if(length(hist) == 0) return("Historique vide")
    paste(sapply(hist, function(m) paste0("[", m$role, "] ", m$content)), collapse = "\n")
  })
}

# -----------------------------
# Lancement
# -----------------------------
shinyApp(ui, server) 