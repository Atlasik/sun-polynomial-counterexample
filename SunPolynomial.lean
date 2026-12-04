import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Counterexample to polynomial conjecture (i) in the comments of
   https://oeis.org/A185636. No degree restriction on g is needed. -/
open Polynomial
namespace SunPolynomial

noncomputable def h : ℤ[X] := 4 * X^2 + X - 1
noncomputable def f : ℤ[X] := -(h^2)

private lemma signs {p : ℤ[X]} (u : IsUnit p) : p = 1 ∨ p = -1 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp u
  rcases Int.isUnit_eq_one_or hr with rfl | rfl <;> simp

private lemma split {p a b : ℤ[X]} (hp : Irreducible p) (eq : p = a*b)
    (ha : ¬ IsUnit (eval 2 a)) (hb : ¬ IsUnit (eval 2 b)) : False := by
  rcases hp.isUnit_or_isUnit eq with u | u
  · exact ha (u.map (evalRingHom 2))
  · exact hb (u.map (evalRingHom 2))

theorem obstruction (g : ℤ[X]) : ¬ Irreducible (f + g^2) := by
  intro hp
  have fac : f + g^2 = (g-h)*(g+h) := by unfold f; ring
  have cases : g = 1+h ∨ g = -1+h ∨ g = 1-h ∨ g = -1-h := by
    rcases hp.isUnit_or_isUnit fac with u | u
    · rcases signs u with e | e
      · exact Or.inl (sub_eq_iff_eq_add.mp e)
      · exact Or.inr (Or.inl (sub_eq_iff_eq_add.mp e))
    · rcases signs u with e | e
      · exact Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq e)))
      · exact Or.inr (Or.inr (Or.inr (eq_sub_of_add_eq e)))
  rcases cases with rfl | rfl | rfl | rfl
  · apply split (a := 2*X+1) (b := 4*X-1) hp
    · unfold f h; ring
    all_goals norm_num [Int.isUnit_iff]
  · apply split (a := 2*X-1) (b := -(4*X+3)) hp
    · unfold f h; ring
    all_goals norm_num [Int.isUnit_iff]
  · apply split (a := 2*X-1) (b := -(4*X+3)) hp
    · unfold f h; ring
    all_goals norm_num [Int.isUnit_iff]
  · apply split (a := 2*X+1) (b := 4*X-1) hp
    · unfold f h; ring
    all_goals norm_num [Int.isUnit_iff]

theorem counterexample :
    ¬ (∀ p : ℤ[X], 0 < p.natDegree → ∃ g : ℤ[X], g.natDegree ≤ p.natDegree ∧
      Irreducible (p + g) ∧ Irreducible (p + g^2)) := by
  intro claim
  have deg : f.natDegree = 4 := by
    have dh : h.natDegree = 2 := by unfold h; compute_degree!
    rw [f, natDegree_neg, natDegree_pow, dh]
  obtain ⟨g, _, _, hg⟩ := claim f (by omega)
  exact obstruction g hg

#print axioms counterexample
end SunPolynomial
