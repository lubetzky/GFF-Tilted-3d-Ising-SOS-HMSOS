-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import TiltedIsing.Impl.RG.Elementary
import Mathlib.Tactic

/-! # Pinned positive-source rows and the terminal scale sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

noncomputable section

/-- A positive ordered source word with one distinguished occurrence, at index zero.
The fibre carries the remaining history addresses relative to that fixed occurrence.
Each word includes its actual edge positions, including repeated edges. -/
abbrev PhysicalT3RootedSourceIndex (E : Finset CoefficientRgEdge)
    (I : (m : ℕ) → (Fin (m + 1) → E) → Type*) :=
  Σ m, Σ w : Fin (m + 1) → E, I m w

/-- Test a signed row at the prescribed positions of its ordered source word. -/
@[expose] def physicalT3RootedSourceTerm {E : Finset CoefficientRgEdge}
    {I : (m : ℕ) → (Fin (m + 1) → E) → Type*} {B : Type*} [SMul ℂ B]
    (row : PhysicalT3RootedSourceIndex E I → B)
    (X : CoefficientRgFiniteSource E) (i : PhysicalT3RootedSourceIndex E I) : B :=
  (∏ p, X (i.2.1 p)) • row i

/-- A cutoff-uniform absolute budget on rooted rows at one source radius.
The bound is on weighted finite subsums before testing in the source amplitude. -/
@[expose] def PhysicalT3RootedSourceBudget {E : Finset CoefficientRgEdge}
    {I : (m : ℕ) → (Fin (m + 1) → E) → Type*} {B : Type*} [Norm B]
    (R b : ℝ) (row : PhysicalT3RootedSourceIndex E I → B) : Prop :=
  ∀ s : Finset (PhysicalT3RootedSourceIndex E I),
    ∑ i ∈ s, R ^ (i.1 + 1) * ‖row i‖ ≤ b

/-- Pointwise signed identification passes a common finite-window bound to the rooted rows. -/
theorem physicalT3_rootedSourceBudget_of_windows
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m + 1) → E) → Type*}
    {B : Type*} [SeminormedAddCommGroup B] {L : Type*} {l : Filter L} [l.NeBot]
    {R b : ℝ} (window : L → PhysicalT3RootedSourceIndex E I → B)
    (row : PhysicalT3RootedSourceIndex E I → B)
    (hPoint : ∀ i, Tendsto (fun t => window t i) l (𝓝 (row i)))
    (hWindow : ∀ s : Finset (PhysicalT3RootedSourceIndex E I), ∀ᶠ t in l,
      ∑ i ∈ s, R ^ (i.1 + 1) * ‖window t i‖ ≤ b) :
    PhysicalT3RootedSourceBudget R b row := by
  intro s
  exact le_of_tendsto (tendsto_finsetSum s fun i _ =>
    tendsto_const_nhds.mul (hPoint i).norm) (hWindow s)

/-- Testing a pinned row on the closed polydisc costs at most its radius weight. -/
theorem physicalT3_rootedSourceTerm_norm_weight
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m + 1) → E) → Type*}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {R : ℝ}
    (row : PhysicalT3RootedSourceIndex E I → B)
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) (i : PhysicalT3RootedSourceIndex E I) :
    ‖physicalT3RootedSourceTerm row X i‖ ≤ R ^ (i.1 + 1) * ‖row i‖ := by
  rw [physicalT3RootedSourceTerm, norm_smul, norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (f := fun p => ‖X (i.2.1 p)‖)
      (g := fun _ => R) (fun _ _ => norm_nonneg _)
      (fun p _ => (norm_le_pi_norm X (i.2.1 p)).trans hX)

/-- Rooted absolute mass controls the identified signed series at every amplitude
on the common closed source polydisc. -/
theorem physicalT3_rootedSourceTerm_norm_le
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m + 1) → E) → Type*}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {R b : ℝ} (row : PhysicalT3RootedSourceIndex E I → B)
    (hBudget : PhysicalT3RootedSourceBudget R b row)
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) {value : B}
    (hSum : HasSum (physicalT3RootedSourceTerm row X) value) :
    ‖value‖ ≤ b := by
  apply le_of_tendsto hSum.norm
  exact Eventually.of_forall fun s => (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => physicalT3_rootedSourceTerm_norm_weight row hX i).trans (hBudget s))

/-- A point source detects a nonzero row in the full rooted budget class,
even when the allowed radius is arbitrarily small. -/
theorem physicalT3_rootedSourceBudget_nonvacuous
    {E : Finset CoefficientRgEdge} (e : E) {R : ℝ} (hR : 0 < R) :
    ∃ (row : PhysicalT3RootedSourceIndex E (fun _ _ => Unit) → ℂ)
      (X : CoefficientRgFiniteSource E) (value : ℂ),
      PhysicalT3RootedSourceBudget R R row ∧ ‖X‖ ≤ R ∧
      HasSum (physicalT3RootedSourceTerm row X) value ∧ value ≠ 0 := by
  classical
  let root : PhysicalT3RootedSourceIndex E (fun _ _ => Unit) := ⟨0, fun _ => e, ()⟩
  let row (i : PhysicalT3RootedSourceIndex E (fun _ _ => Unit)) : ℂ :=
    if i = root then 1 else 0
  let X : CoefficientRgFiniteSource E := Pi.single e (R : ℂ)
  have hrow (i : PhysicalT3RootedSourceIndex E (fun _ _ => Unit)) (hi : i ≠ root) :
      row i = 0 := ite_eq_right hi
  have hprod : physicalT3RootedSourceTerm row X root = (R : ℂ) := by
    simp [physicalT3RootedSourceTerm, row, root, X]
  refine ⟨row, X, R, ?_, ?_, ?_, Complex.ofReal_ne_zero.mpr hR.ne'⟩
  · intro s
    by_cases hs : root ∈ s
    · rw [Finset.sum_eq_single_of_mem root hs (fun i _ hi => by rw [hrow i hi, norm_zero, mul_zero])]
      simp [root, row]
    · rw [Finset.sum_eq_zero (fun i hi => by
        have hn : i ≠ root := fun h => hs (h ▸ hi)
        rw [hrow i hn, norm_zero, mul_zero])]
      exact hR.le
  · apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    by_cases hi : i = e
    · simp [X, hi, abs_of_pos hR]
    · simp [X, Pi.single_eq_of_ne hi, hR.le]
  · rw [← hprod]
    exact hasSum_single root fun i hi => by rw [physicalT3RootedSourceTerm, hrow i hi, smul_zero]

end

end TiltedIsing.Impl.RG.Packet3
