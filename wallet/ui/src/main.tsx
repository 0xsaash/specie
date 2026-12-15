// Entry point of the wallet UI: mounts the App inside an ErrorBoundary under React.StrictMode.
// The boundary keeps the window usable after a render crash, so a locked wallet's Restore path
// stays reachable and the user can recover in-app without restarting.

import React from "react";
import ReactDOM from "react-dom/client";
import App from "./App";
import { ErrorBoundary } from "./components/ErrorBoundary";
import "./styles.css";

ReactDOM.createRoot(document.getElementById("root")!).render(
  <React.StrictMode>
    <ErrorBoundary>
      <App />
    </ErrorBoundary>
  </React.StrictMode>,
);
