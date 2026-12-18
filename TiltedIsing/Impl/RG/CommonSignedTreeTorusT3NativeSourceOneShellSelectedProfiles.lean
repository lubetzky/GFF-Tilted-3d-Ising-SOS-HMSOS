-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellBulkAnchor

import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # Anchor profiles of the mixed selected occurrence word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The mixed selected input supplies the same mass to the residual and
shift comparisons. A bulk slot uses the pinned mass, while a sourced slot
uses the sum over all its absolute anchors in the selected planar colour
sector. -/
theorem JetKernelOneStepColorDatum.mixedAnchor_profiles_of_norm
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, (V i).FiniteAt κ ρ s)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows)
    (hF : ∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 κ ρ s < ⊤)
    (heven : ∀ i, Even (d.degree i + 2))
    (root : Fin (r + 1)) (hroot : 0 < m root)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i
      else d.liftedSourcedInput (F i) χ ρ s i
    let Y (i : Fin (r + 1)) := {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let A (i : Fin (r + 1)) (y : Y i) (t : ℤ × ℤ) := (s ^ 2)⁻¹ *
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    let Ahat (i : Fin (r + 1)) (y : Y i) :=
      if m i = 0 then A i y 0 else ∑' t, A i y t
    let c (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V κ s c i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) κ ρ s (d.color i) a x)).toReal
    (∀ i, HasSum (Ahat i) (Nm i)) ∧
      (∀ i, m i ≠ 0 → ∀ y, Summable (A i y)) ∧
      (∀ i y t, A i y t ≤ Ahat i y) ∧
      HasSum (fun p : Y root × (ℤ × ℤ) => A root p.1 p.2) (Nm root) ∧
      (∀ i y t, (s ^ 2)⁻¹ *
        Real.exp (κ * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (sourcedNoSources i) (fun j => (y.val j).2 + t)))) *
        ‖sourcedShiftInput Γ d.family root e K κ s i (fun j => (y.val j).1)
          (fun j => (y.val j).2 + t)‖ ≤ Ahat i y) := by
  intro τ χ K Y A Ahat c Nm
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one p θ hθ
  have hχ (a : JetLeg) (y : ℤ × ℤ) : ‖χ a y‖ = 1 := by
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  have hA (i) (y : Y i) (t : ℤ × ℤ) : 0 ≤ A i y t := by
    dsimp only [A]
    positivity
  have hsourced (i) (hi : m i ≠ 0) :
      HasSum (fun p : Y i × (ℤ × ℤ) => A i p.1 p.2) (Nm i) := by
    simpa only [A, K, Nm, ite_eq_right hi] using
      d.liftedSourcedInput_anchor_hasSum_of_norm i (e i) (F i) χ hχ κ ρ s hρ hs
        (hF i hi) (heven i) (pivot i)
  have hbulk (i) (hi : m i = 0) (y : Y i) (t : ℤ × ℤ) :
      A i y t = (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖d.liftedInput V τ ρ s i (fun j => (y.val j).1) (fun j => (y.val j).2)‖ := by
    let e₀ : Fin 0 → ℤ × ℤ := e i ∘ Fin.cast hi.symm
    have hd (x : Fin (d.family.words i).length → ℤ × ℤ) :
        planarTupleDiameter (Sum.elim (e i) x) = planarTupleDiameter (Sum.elim e₀ x) := by
      rw [planarTupleDiameter_sum_elim_eq_diam, planarTupleDiameter_sum_elim_eq_diam]
      have hr := (finCongr hi.symm).surjective.range_comp
        (fun j => rgIntegerDisplacement (e i j))
      change Set.range (fun j => rgIntegerDisplacement (e₀ j)) = _ at hr
      rw [hr]
    simp only [A, K, ite_eq_left hi, hd]
    exact d.liftedInput_weighted_norm_at_anchor V θ κ ρ s i _ _ t e₀
  have hrows (i) (hi : m i ≠ 0) := sourcedAnchorProfile_of_hasSum (A i) (hA i) (hsourced i hi)
  refine ⟨?_, fun i hi => (hrows i hi).1, ?_, hsourced root hroot.ne', ?_⟩
  · intro i
    by_cases hi : m i = 0
    · obtain ⟨hT, hM⟩ := d.liftedInput_mass V τ hτ κ ρ s hρ hs i (hV i) (pivot i)
      simp only [Ahat, Nm, ite_eq_left hi, hbulk i hi]
      exact hM ▸ hT.hasSum
    · simpa only [Ahat, ite_eq_right hi] using (hrows i hi).2.2
  · intro i y t
    by_cases hi : m i = 0
    · rw [show Ahat i y = A i y 0 from if_pos hi, hbulk i hi, hbulk i hi]
    · simpa only [Ahat, ite_eq_right hi] using (hrows i hi).2.1 y t
  · intro i y t
    by_cases hi : m i = 0
    · rw [mul_assoc, sourcedShiftInput_weighted_norm_of_trivial Γ d.family root e K κ s i (Or.inr hi)]
      rw [← mul_assoc]
      change A i y t ≤ Ahat i y
      rw [show Ahat i y = A i y 0 from if_pos hi, hbulk i hi, hbulk i hi]
    · have hsum : Summable (fun t => (s ^ 2) * A i y t) := ((hrows i hi).1 y).mul_left _
      have heq (u : ℤ × ℤ) : (s ^ 2) * A i y u =
          Real.exp (κ * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i) (fun j => (y.val j).2 + u)))) *
            ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + u)‖ := by
        dsimp only [A]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
      simpa only [Ahat, A, ite_eq_right hi] using sourcedShiftInput_dom_of_anchor Γ d.family root e K κ s i
        (fun j => (y.val j).1) (fun j => (y.val j).2) (hsum.congr heq) t

end TiltedIsing.Impl.RG
