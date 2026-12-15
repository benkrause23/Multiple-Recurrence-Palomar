"""Regression tests for the repository's source and axiom checks."""
import unittest
from pathlib import Path
from check_proof_policy import check_report, check_source


class ProofPolicy(unittest.TestCase):
    def test_comments(self):
        check_source(Path('Solution.lean'), '/- nested /- axiom -/ sorry -/\n-- unsafe')

    def test_challenge(self):
        check_source(Path('Challenge.lean'), 'theorem t : True := by sorry')
        for src in ['sorry sorry', 'admit', '']:
            with self.assertRaises(ValueError):
                check_source(Path('Challenge.lean'), src)

    def test_solution(self):
        for src in ['sorry', 'admit', 'axiom X : False', 'native_decide', 'run_tac',
                    'set_option debug.skipKernelTC true', 'public import Challenge',
                    'import all Challenge', 'Lean.ofReduceBool']:
            with self.subTest(src=src), self.assertRaises(ValueError):
                check_source(Path('Solution.lean'), src)

    def test_axioms(self):
        report = "'A' depends on axioms: [propext, Classical.choice, Quot.sound]"
        check_report(report, ['A'])
        for bad in ['', report.replace('propext', 'sorryAx'), report.replace("'A'", "'B'")]:
            with self.assertRaises(ValueError):
                check_report(bad, ['A'])


if __name__ == '__main__':
    unittest.main()
