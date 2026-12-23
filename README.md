# Depth and area bounds for Gale’s Nim

[Paper A025](https://doi.org/10.5281/zenodo.25568313) · [Full data and Lean sources](https://doi.org/10.5281/zenodo.25567316)

In Gale’s Nim with a variable stopping threshold, adding two heaps of size two can preserve both the legal height-labelled paths up to a chosen depth and every value on them. For larger heaps of sizes five and eight and surplus Q at least three, the least uniform onset in the stopping threshold is Q plus the depth. Even at depth zero the uniform allowance for arbitrary shapes grows linearly in their excess area.

Two foundational obligations and five threshold results are compared. Large heaps are encoded by their excesses over two. The positive-depth allowance is an integer, while the root allowance is a natural number. The other parts of the paper are outside this snapshot.

Use Lean 4.36.0 with the committed Lake manifest. Run `lake exe cache get`, then
`lake build` and `lake comparator`. Solution imports the proof chain in math/.
Challenge is an independent specification. Its seven placeholders are never imported
by Solution. See formalization.yaml for the correspondence and the role of AI assistance.
