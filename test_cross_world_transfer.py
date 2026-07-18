from __future__ import annotations

import json
import os
import unittest
from pathlib import Path

import cross_world_transfer as cwt


class CrossWorldTransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(__file__).resolve().parent
        cls.result = json.loads(
            (cls.root / cwt.RESULT_FILENAME).read_text(encoding="utf-8")
        )

    def test_release_and_parent_boundaries_pass(self) -> None:
        self.assertEqual(self.result["version"], "0.3.0")
        self.assertEqual(self.result["lineage_version"], "3.13.0")
        self.assertTrue(self.result["audit"]["passed"])
        self.assertTrue(self.result["upstream_v310_audit"]["passed"])
        self.assertEqual(
            self.result["frozen_policy_parent"]["identity_sha256"],
            cwt.V020_IDENTITY_SHA256,
        )
        self.assertEqual(
            self.result["frozen_policy_parent"]["schedule_sha256"],
            cwt.V020_SUCCESSOR_SCHEDULE_SHA256,
        )

    def test_direct_stratified_world_is_unique_and_not_a_three_world_lift(self) -> None:
        world = self.result["direct_stratified_four_world_certificate"]
        self.assertEqual(world["operation_count"], 16384)
        self.assertEqual(world["unique_table_count"], 16384)
        self.assertEqual(
            tuple(world["stratum_order"]),
            cwt.DIRECT_STRATUM_ORDER,
        )
        self.assertFalse(
            self.result["protocol"][
                "three_world_operation_tables_used_in_target_generation"
            ]
        )
        self.assertEqual(
            world["stratum_operation_counts"],
            {
                "affine_v4_exhaustive": 1022,
                "commutative_hash": 2048,
                "conservative_exhaustive": 4096,
                "full_space_hash": 6354,
                "idempotent_hash": 2048,
                "left_unary_exhaustive": 192,
                "quasigroup_exhaustive": 432,
                "right_unary_exhaustive": 192,
            },
        )

    def test_four_state_profile_recognizes_projection_and_group(self) -> None:
        projection = tuple(left for left in range(4) for _right in range(4))
        projection_profile = cwt.four_table_profile(projection)
        self.assertTrue(projection_profile["left_projection"])
        self.assertTrue(projection_profile["associative"])
        self.assertTrue(projection_profile["conservative"])
        self.assertFalse(projection_profile["essential_both"])

        cyclic_group = tuple(
            (left + right) % 4
            for left in range(4)
            for right in range(4)
        )
        group_profile = cwt.four_table_profile(cyclic_group)
        self.assertTrue(group_profile["group"])
        self.assertTrue(group_profile["monoid"])
        self.assertTrue(group_profile["quasigroup"])

    def test_all_portable_predicates_are_informative(self) -> None:
        audit = self.result["target_vocabulary_audit"]
        self.assertEqual(audit["empty_atoms"], [])
        self.assertEqual(audit["universal_atoms"], [])
        self.assertEqual(audit["canonical_informative_atom_count"], 26)
        self.assertEqual(
            audit["extent_alias_groups"],
            [{
                "atoms": ["associative", "semigroup"],
                "canonical_atom": "associative",
                "positive_count": 285,
            }],
        )

    def test_frozen_schedule_is_label_firewalled(self) -> None:
        primary = self.result["prospective_transfer"][
            "frozen_v020_shortest_first_policy"
        ]
        self.assertEqual(
            primary["schedule_sha256"],
            cwt.V020_SUCCESSOR_SCHEDULE_SHA256,
        )
        self.assertFalse(
            self.result["protocol"][
                "target_predicate_extents_used_during_schedule_construction"
            ]
        )
        self.assertTrue(all(
            set(row).isdisjoint(cwt.VERIFIER_ONLY_FIELDS)
            for row in self.result["public_successor_schedule"]
        ))

    def test_prospective_policy_transfers_exactly(self) -> None:
        primary = self.result["prospective_transfer"][
            "frozen_v020_shortest_first_policy"
        ]
        self.assertEqual(
            (
                primary["exact_clause_count"],
                primary["literal_minimal_exact_clause_count"],
                primary["irredundant_promoted_basis_count"],
            ),
            (203, 192, 74),
        )
        recall = primary["theory_recall"]
        self.assertEqual(recall["complete_basis_entailment_count"], 54)
        self.assertEqual(
            recall["complete_literal_minimal_theorem_entailment_count"],
            209,
        )
        self.assertAlmostEqual(
            recall["complete_literal_minimal_theorem_recall"],
            209 / 288,
        )

    def test_shape_matched_controls_are_decisively_lower(self) -> None:
        controls = self.result["prospective_transfer"][
            "shape_matched_syntax_controls"
        ]
        self.assertEqual(controls["control_count"], 64)
        self.assertEqual(
            controls["literal_minimal_exact_clause_count_summary"]["maximum"],
            61,
        )
        self.assertEqual(
            controls[
                "complete_literal_minimal_theorem_entailment_count_summary"
            ]["maximum"],
            64,
        )
        reference_shape = self.result["prospective_transfer"][
            "frozen_v020_shortest_first_policy"
        ]["shape_profile"]
        self.assertTrue(all(
            row["shape_profile"] == reference_shape
            for row in controls["controls"]
        ))

    def test_shape_identical_source_controls_isolate_tie_break(self) -> None:
        controls = self.result["prospective_transfer"][
            "source_exact_shape_matched_tie_controls"
        ]
        self.assertEqual(controls["control_count"], 64)
        reference_shape = self.result["prospective_transfer"][
            "frozen_v020_shortest_first_policy"
        ]["shape_profile"]
        self.assertTrue(all(
            row["shape_profile"] == reference_shape
            for row in controls["controls"]
        ))
        self.assertEqual(
            controls["exact_clause_count_summary"]["maximum"],
            207,
        )
        self.assertEqual(
            controls["literal_minimal_exact_clause_count_summary"]["maximum"],
            196,
        )
        self.assertEqual(
            controls["complete_basis_entailment_count_summary"]["maximum"],
            60,
        )
        self.assertEqual(
            controls[
                "complete_literal_minimal_theorem_entailment_count_summary"
            ]["maximum"],
            226,
        )
        self.assertEqual(
            controls[
                "complete_literal_minimal_theorem_entailment_count_summary"
            ]["count_above_reference"],
            23,
        )

    def test_random_order_control_exposes_raw_basis_metric_failure(self) -> None:
        controls = self.result["prospective_transfer"][
            "source_exact_random_order_controls"
        ]
        self.assertEqual(controls["control_count"], 64)
        self.assertEqual(
            controls["irredundant_promoted_basis_count_summary"]["mean"],
            77.15625,
        )
        self.assertEqual(
            controls["irredundant_promoted_basis_count_summary"][
                "count_above_reference"
            ],
            47,
        )
        self.assertEqual(
            controls["literal_minimal_exact_clause_count_summary"]["maximum"],
            128,
        )
        self.assertEqual(
            controls["complete_basis_entailment_count_summary"]["maximum"],
            47,
        )
        self.assertLess(
            controls[
                "complete_literal_minimal_theorem_entailment_count_summary"
            ]["mean"],
            209,
        )

    def test_complete_source_pool_defines_the_recall_denominator(self) -> None:
        complete = self.result["complete_source_theorem_pool_transfer"]
        self.assertTrue(complete["scope"].startswith("benchmark-complete"))
        self.assertEqual(
            (
                complete["query_count"],
                complete["exact_clause_count"],
                complete["literal_minimal_exact_clause_count"],
                complete["irredundant_promoted_basis_count"],
            ),
            (644, 486, 288, 79),
        )

    def test_shortest_first_dominates_active_memory_at_restricted_budgets(self) -> None:
        rows = self.result["budget_transfer"]
        self.assertEqual([row["query_budget"] for row in rows], [64, 128, 256])
        self.assertEqual(
            [
                row["frozen_v020_shortest_first"][
                    "complete_literal_minimal_theorem_entailment_count"
                ]
                for row in rows
            ],
            [64, 122, 209],
        )
        self.assertEqual(
            [
                row["historical_v010_active_memory"][
                    "complete_literal_minimal_theorem_entailment_count"
                ]
                for row in rows
            ],
            [33, 101, 204],
        )

    @unittest.skipUnless(
        os.environ.get("YOUVAN_RUN_SLOW_TESTS") == "1",
        "set YOUVAN_RUN_SLOW_TESTS=1 to rebuild the full benchmark",
    )
    def test_slow_full_rebuild_matches_frozen_result(self) -> None:
        rebuilt = cwt.build_cross_world_result(self.root)
        self.assertEqual(rebuilt, self.result)

    def test_promoted_basis_and_identity_are_bound(self) -> None:
        primary = self.result["prospective_transfer"][
            "frozen_v020_shortest_first_policy"
        ]
        promoted_ids = set(primary["promoted_basis_ids"])
        ledger_ids = {
            row["clause_id"]
            for row in primary["verified_ledger"]
            if row["promoted"]
        }
        self.assertEqual(promoted_ids, ledger_ids)
        payload = {
            key: value
            for key, value in self.result.items()
            if key != "identity_sha256"
        }
        self.assertEqual(
            self.result["identity_sha256"],
            cwt.canonical_json_sha256(payload),
        )


if __name__ == "__main__":
    unittest.main()
