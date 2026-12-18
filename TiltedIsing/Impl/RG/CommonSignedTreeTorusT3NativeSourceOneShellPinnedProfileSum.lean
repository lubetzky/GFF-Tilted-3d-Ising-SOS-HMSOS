-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellBulkAnchor

import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # Absolute mass of a sourced child in a mixed selected word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The selected sourced colour has a joint mass over relative words and absolute anchors. -/
theorem JetKernelOneStepColorDatum.mixedAnchor_absolute_hasSum_of_norm
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (V : Fin (r + 1) → JetKernel p)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows)
    (i : Fin (r + 1)) (hi : m i ≠ 0)
    (hF : planarSourcedJetRowNorm (e i) (F i) 2 κ ρ s < ⊤)
    (heven : Even (d.degree i + 2))
    (pivot : Fin (d.family.words i).length) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let u (j : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree j + 2) * (Real.sqrt s) ^ (d.degree j + 2) : ℝ) : ℂ)
    let Nm := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V κ s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) κ ρ s
          (d.color i) a x)).toReal
    HasSum (fun p : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
      (y pivot).2 = 0} × (ℤ × ℤ) =>
        (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
        ‖K (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) Nm := by
  intro τ χ K u Nm
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one p θ hθ
  have hχ (a : JetLeg) (y : ℤ × ℤ) : ‖χ a y‖ = 1 := by
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  simpa only [K, Nm, ite_eq_right hi] using
    d.liftedSourcedInput_anchor_hasSum_of_norm i (e i) (F i) χ hχ κ ρ s hρ hs hF heven pivot

end TiltedIsing.Impl.RG
