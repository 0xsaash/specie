// The transport seam between the wallet UI and its backend.
// A transport takes a JSON-RPC method and params and returns the `result`, throwing RpcError on a
// JSON-RPC error. Implementations are interchangeable: the client and screens are transport-blind.

/** Error carrying the JSON-RPC error code alongside its message. */
export class RpcError extends Error {
  code: number;
  constructor(code: number, message: string) {
    super(message);
    this.code = code;
    this.name = "RpcError";
  }
}

/** Backend connection that performs JSON-RPC calls and reports a display label. */
export interface RpcTransport {
  readonly label: string;
  readonly isReal: boolean;
  call<T = unknown>(method: string, params?: Record<string, unknown>): Promise<T>;
}
