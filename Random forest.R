ml_model_store <- reactiveValues(glm = NULL, rf = NULL, best = NULL, roc = NULL)

observe({
  if (file.exists(best_model_path)) {
    ml_model_store$best <- readRDS(best_model_path)
    output$train_status <- renderText({ "Modèle chargé automatiquement depuis best_model.rds" })
  } else {
    output$train_status <- renderText({ "Aucun modèle trouvé. Veuillez entraîner un modèle." })
  }
})
