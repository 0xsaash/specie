import { useCallback, useEffect, useState } from "react";

// Tiny data-loading hook.
// Screens render walletd's answers and hold no protocol logic. pollMs > 0 re-runs fn on that
// interval so live values (chain tip, vault staleness, daemon lock state) keep updating. Polls are
// quiet: they refresh data without flashing the loading state. The initial load and an explicit
// reload() still surface loading.
/** Runs fn on mount and when deps change, optionally polling every pollMs; returns data, err, loading, */
export function useAsync<T>(fn: () => Promise<T>, deps: unknown[] = [], pollMs = 0) {
  const [data, setData] = useState<T>();
  const [err, setErr] = useState<string>();
  const [loading, setLoading] = useState(true);

  // eslint-disable-next-line react-hooks/exhaustive-deps
  const run = useCallback((quiet = false): Promise<void> => {
    if (!quiet) setLoading(true);
    setErr(undefined);
    return fn()
      .then(setData)
      .catch((e) => setErr(e?.message ?? String(e)))
      .finally(() => setLoading(false));
  }, deps);

  useEffect(() => {
    void run();
    if (pollMs > 0) {
      const id = setInterval(() => void run(true), pollMs);
      return () => clearInterval(id);
    }
  }, [run, pollMs]);

  return { data, err, loading, reload: run };
}
