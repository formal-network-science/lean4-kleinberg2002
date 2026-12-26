# Kleinberg 2002, in Lean

A Lean 4 formalization, in progress, of Kleinberg (2002), "An Impossibility Theorem for Clustering", <https://proceedings.neurips.cc/paper_files/paper/2002/hash/43e4e6a6f341e00671e123714de019a8-Abstract.html>.

This paper belongs to the hub [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
