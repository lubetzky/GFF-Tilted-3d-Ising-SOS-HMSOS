-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowScalarJet
public import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Quadratic scalar-jet estimate at one reference integration step -/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

private theorem normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The scalar has no local carry or one-local-endpoint contribution.
Its surviving norm costs are linear in the previous irrelevant input
and quadratic in the full input. The shell estimate used here is the
literal one-step estimate at ratio one, since the scalar is read before
the output is normalized. -/
theorem criticalReferenceComplexScalarReadout_le_of_oneStepEstimate
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : ℕ → JetKernelOneStepPairingData D.shell.p) (j : ℕ)
      (I : JetKernel D.shell.p) (l : ℂ) (ρ c₁ cΓ Cs ε x y : ℝ),
      let s := infraredScale D.shell j
      let V := (JetKernel.localize D.shell.p s ⟨0, 0, l⟩).add I
      let G := jetKernelCanonicalIntegration g
      G.OneStepEstimate j κ ρ s c₁ cΓ Cs ε 1 →
      0 ≤ ε → (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      1 ≤ ρ → 0 ≤ Cs → 0 ≤ x → 0 ≤ y →
      V.normAt κ ρ s ≤ ENNReal.ofReal x → I.normAt κ ρ s ≤ ENNReal.ofReal y →
      I.IsIrrelevant → 0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      ‖(-((G.integration j V).localReadout (infraredScale D.shell (j + 1))).slope 0 0) /
        linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤
        CL * ρ⁻¹ ^ 2 * (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * y + 2 * (c₁ / cΓ) * x ^ 2) /
          ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  obtain ⟨CL, hCL, hb⟩ := jetLocalReadout_pretrim_bound κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro D g j I l ρ c₁ cΓ Cs ε x y
  dsimp only
  let s := infraredScale D.shell j
  let L := JetKernel.localize D.shell.p s ⟨0, 0, l⟩
  let V := L.add I
  let G := jetKernelCanonicalIntegration g
  intro hA hε hres hρ hCs hx hy hV hI hir hlam hsmall
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  let S := G.selfPart j I
  let U := G.selfPart j V
  let P := G.branchingPart j V
  let M := U.add (S.smul (-1))
  have hζ : ‖(1 : ℂ) - 1‖ ≤ ε := by simpa using hε
  have hself (W : JetKernel D.shell.p) (z : ℝ) (hz : 0 ≤ z)
      (hw : W.normAt κ ρ s ≤ ENNReal.ofReal z) :
      (G.selfPart j W).pretrimNorm κ ρ s ≤
        ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * z) := by
    have h := (G.selfPart_pretrimNorm_le_of_oneStepNormEstimate
      j κ ρ s c₁ cΓ Cs ε 1 hA hζ hres W).trans (mul_le_mul_right hw _)
    rw [normalize_one, ← ENNReal.ofReal_mul' hz] at h
    exact h
  have hP : P.pretrimNorm κ ρ s ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
    simpa only [normalize_one] using G.branchingPart_quadratic_bound_of_oneStepNormEstimate
      j κ ρ s c₁ cΓ Cs ε 1 hA hζ hres V x hx hV hlam hsmall
  have hS := hself I y hy hI
  have hfin (K : JetKernel D.shell.p) {b : ℝ} (h : K.pretrimNorm κ ρ s ≤ ENNReal.ofReal b) :
      K.FiniteAt κ ρ (s/2) :=
    K.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le (h.trans_lt ENNReal.ofReal_lt_top)
  have hfinFromNorm (K : JetKernel D.shell.p) {b : ℝ} (h : K.normAt κ ρ s ≤ ENNReal.ofReal b) :
      K.FiniteAt κ ρ (s/2) := by
    apply hfin K (b := 2 * b)
    refine (K.pretrimNorm_le_twice_normAt κ ρ s hρ' hs).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [ENNReal.ofReal_ofNat] using mul_le_mul_right h (2 : ENNReal)
  have hVfin := hfinFromNorm V hV
  have hSfin := hfin S hS
  have hUfin := hfin U (hself V x hx hV)
  have hPfin := hfin P hP
  have hMfin := hUfin.add (hSfin.smul (-1)) (by positivity : 0 ≤ s/2)
  have hMoff n a z (hn : ¬ jetSelfLocalWord a z) : M.value n a z = 0 := by
    change U.value n a z + (-1) * S.value n a z = 0
    rw [show U.value n a z = S.value n a z from jetCanonicalSelfPart_add_local_value
      g j s ⟨0, 0, l⟩ I n a z hn]
    ring
  have hMsite : M.IsOnsite := fun n a z hz => hMoff n a z (fun h => hz h.2.2)
  have hMjet : ∀ a z, M.value 2 a z ≠ 0 → jetWordOrder a = 0 :=
    fun a z h => (not_not.mp (fun hn => h (hMoff 2 a z hn))).2.1
  have hUeq : U = S.add M := by
    apply JetKernel.ext_value
    funext n a z
    change U.value n a z = S.value n a z + (U.value n a z + (-1) * S.value n a z)
    ring
  have hIjet := hir.localReadout_eq_zero (lt_of_le_of_lt hI ENNReal.ofReal_lt_top)
    hκ hρ' hs (s/2)
  have hLjet : (L.localReadout (s/2)).slope 0 0 = 0 := by
    change deriv (fun t : ℝ => L.symbol 1 (jetQuadraticLabels 0)
      (fun _ => t • jetMomentumBasis 0)) 0 = 0
    simp [L, JetKernel.localize_quadratic_symbol]
  have hVjet : (V.localReadout (s/2)).slope 0 0 = 0 := by
    have hLa := (JetKernel.localize_finiteAt D.shell.p κ ρ (s/2) ⟨0, 0, l⟩)
    have hLeq : L = JetKernel.localize D.shell.p (s/2) ⟨0, 0, l⟩ := by
      simp [L, JetKernel.localize]
    have hLf : L.FiniteAt κ ρ (s/2) := hLeq.symm ▸ hLa
    have ha := hLf.localReadout_add (hfinFromNorm I hI) hκ hρ' (by positivity : 0 < s/2) (s/2)
    rw [show V = L.add I from rfl, ha, hIjet]
    simp [JetLocalCoefficients.add, hLjet]
  have hjet : ((G.integration j V).localReadout (s/2)).slope 0 0 =
      ((S.add P).localReadout (s/2)).slope 0 0 := by
    change (((V.add U).add P).localReadout (s/2)).slope 0 0 = _
    have ht : 0 < s/2 := by positivity
    rw [(hVfin.add hUfin ht.le).localReadout_add hPfin hκ hρ' ht,
      hVfin.localReadout_add hUfin hκ hρ' ht,
      hSfin.localReadout_add hPfin hκ hρ' ht, hUeq,
      hSfin.localReadout_add hMfin hκ hρ' ht]
    simp [JetLocalCoefficients.add, hVjet]
    exact hMsite.slope_eq_zero_of_zeroJets hMjet (s/2) 0 0
  have hpre : (S.add P).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * y + 2 * (c₁ / cΓ) * x ^ 2) := by
    apply ((S.add_pretrimNorm_le P κ ρ s hs.le).trans (add_le_add hS hP)).trans_eq
    exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hm := (hb D.shell.p (S.add P) ρ s hρ hs).trans
    (mul_le_mul_right hpre (ENNReal.ofReal (CL * ρ⁻¹ ^ 2)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ CL * ρ⁻¹ ^ 2)] at hm
  have hm' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
  have hentry : ‖((S.add P).localReadout (s/2)).slope 0 0‖ ≤
      (((S.add P).localReadout (s/2)).magnitude : ℝ) := by
    exact_mod_cast (Finset.le_sup (s := Finset.univ)
      (f := fun wa : Fin 2 × Fin 2 => ‖((S.add P).localReadout (s/2)).slope wa.1 wa.2‖₊)
      (Finset.mem_univ (0, 0))).trans ((le_max_right _ _).trans (le_max_left _ _))
  rw [norm_div, norm_neg, infraredScale_succ, hjet]
  exact div_le_div_of_nonneg_right (hentry.trans hm') (norm_nonneg _)

/-- The physical scalar readout is the real part of the bounded
complex scalar. -/
theorem criticalReferenceScalarReadout_le_of_oneStepEstimate
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : ℕ → JetKernelOneStepPairingData D.shell.p) (j : ℕ)
      (I : JetKernel D.shell.p) (l : ℂ) (ρ c₁ cΓ Cs ε x y : ℝ),
      let s := infraredScale D.shell j
      let V := (JetKernel.localize D.shell.p s ⟨0, 0, l⟩).add I
      let G := jetKernelCanonicalIntegration g
      G.OneStepEstimate j κ ρ s c₁ cΓ Cs ε 1 →
      0 ≤ ε → (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      1 ≤ ρ → 0 ≤ Cs → 0 ≤ x → 0 ≤ y →
      V.normAt κ ρ s ≤ ENNReal.ofReal x → I.normAt κ ρ s ≤ ENNReal.ofReal y →
      I.IsIrrelevant → 0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      |criticalReferenceScalarReadout D j (G.integration j V)| ≤
        CL * ρ⁻¹ ^ 2 * (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * y + 2 * (c₁ / cΓ) * x ^ 2) /
          ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  obtain ⟨CL, hCL, h⟩ := criticalReferenceComplexScalarReadout_le_of_oneStepEstimate κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro D g j I l ρ c₁ cΓ Cs ε x y
  dsimp only
  intro hA hε hres hρ hCs hx hy hV hI hir hlam hsmall
  apply (Complex.abs_re_le_norm _).trans
  simpa only [neg_div, norm_neg] using
    h D g j I l ρ c₁ cΓ Cs ε x y hA hε hres hρ hCs hx hy hV hI hir hlam hsmall

end TiltedIsing.Impl.RG
