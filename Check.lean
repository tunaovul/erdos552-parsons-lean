import Erdos552Parsons

/-! Checks that `Erdos552Parsons.parsons` proves `Erdos552Parsons.statement` and prints the axioms
the proof depends on. -/

theorem check : Erdos552Parsons.statement := Erdos552Parsons.parsons

#print axioms check
