import React from "react";

// Root error boundary for the wallet UI.
// A render crash in any screen would otherwise unmount the whole React tree to a blank window,
// hiding entry points such as Restore on a locked daemon. The boundary shows the error with
// "Try again" (reset and re-render the children) and "Reload interface" (reload the webview,
// reconnecting to the still-running walletd without restarting the app).
// It is a class component because only getDerivedStateFromError / componentDidCatch catch
// descendant render errors.
type Props = { children: React.ReactNode };
type State = { error: Error | null };

export class ErrorBoundary extends React.Component<Props, State> {
  state: State = { error: null };

  static getDerivedStateFromError(error: Error): State {
    return { error };
  }

  componentDidCatch(error: Error, info: React.ErrorInfo) {
    console.error("[ui] uncaught render error:", error, info.componentStack);
  }

  render() {
    const { error } = this.state;
    if (!error) return this.props.children;
    return (
      <div className="center">
        <div className="card" role="alert">
          <h1 className="unlock-title">Something went wrong</h1>
          <p className="unlock-sub">
            The interface hit an unexpected error. Your wallet daemon is still running — recover without
            restarting the app.
          </p>
          <ErrText msg={error.message} />
          <button
            className="btn primary btn-full"
            style={{ marginTop: 14 }}
            onClick={() => this.setState({ error: null })}
          >
            Try again
          </button>
          <button
            className="btn ghost btn-full"
            style={{ marginTop: 10 }}
            onClick={() => window.location.reload()}
          >
            Reload interface
          </button>
        </div>
      </div>
    );
  }
}

function ErrText({ msg }: { msg?: string }) {
  if (!msg) return null;
  return <div className="err">⚠ {msg}</div>;
}
