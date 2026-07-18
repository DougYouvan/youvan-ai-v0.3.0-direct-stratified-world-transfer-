# v0.3.0 Revision Notes

This corrected archive preserves the original frozen v0.2.0 theorem schedule and the exact 16,384-operation target benchmark while narrowing the public interpretation and improving reproducibility.

Changes:

1. Replaced “independent four-state world” branding with “direct stratified four-state benchmark.”
2. Added 64 reproducible exact-source, shape-identical tie controls.
3. Recorded that the shortest-first shape restriction transfers robustly, while the final hash tie-break is not privileged.
4. Scoped every completeness claim to the declared benchmark.
5. Removed an obsolete duplicate `audit_cross_world_result` definition.
6. Added an opt-in slow integration test that rebuilds the complete result and compares it exactly with the frozen JSON.
7. Updated repository naming, citation metadata, package description, tests, and reproduction output.
8. Memoized immutable syntactic and source-exact clause pools.
9. Replaced full shape-control pool sorting with exact deterministic top-k selection.
10. Verified that every mathematical field and control result is unchanged; only the bound source hash and result identity changed.
11. Regenerated the frozen result and integrity manifest.

The benchmark tables and frozen v0.2.0 schedule are unchanged.
