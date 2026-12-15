// Coin selection shared between the Coins screen and the Send composer.
// The Coins screen ticks coins and Send spends them via coins[]. A tiny external store lets either
// screen read and update the selection without threading props through the shell. Entries are whole
// CoinEntry values so Send has value and coinId without re-fetching. Cleared after a successful send.
import { useSyncExternalStore } from "react";
import type { CoinEntry } from "../rpc/types";

let selected: CoinEntry[] = [];
const subs = new Set<() => void>();
const emit = () => subs.forEach((f) => f());

export const selection = {
  get: () => selected,
  set: (coins: CoinEntry[]) => {
    selected = coins;
    emit();
  },
  toggle: (coin: CoinEntry) => {
    selected = selected.some((c) => c.coinId === coin.coinId)
      ? selected.filter((c) => c.coinId !== coin.coinId)
      : [...selected, coin];
    emit();
  },
  has: (id: string) => selected.some((c) => c.coinId === id),
  clear: () => {
    if (selected.length) {
      selected = [];
      emit();
    }
  },
  subscribe: (f: () => void) => {
    subs.add(f);
    return () => void subs.delete(f);
  },
};

/** React hook returning the current coin selection and re-rendering on change. */
export function useSelection(): CoinEntry[] {
  return useSyncExternalStore(selection.subscribe, selection.get, selection.get);
}
