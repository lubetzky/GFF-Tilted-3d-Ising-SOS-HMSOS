-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPreparedChirality
public import TiltedIsing.Impl.Reference.C3QuarticPreparedSelectedShell
public import TiltedIsing.Impl.Reference.C3QuarticQuarterTurnUV
import all TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
import all TiltedIsing.Impl.Reference.C3QuarticQuarterTurnShell
import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import Mathlib.Tactic

/-! # Vanishing of the prepared native quadratic on the C.3 history -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem quarterTurn_coord_tendsto {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (V : ℤ → Alg (irDim c L)) (v : Alg (irDim c L))
    (hV : ∀ S, Tendsto (fun N => (basis _).coord S (V N)) atTop (𝓝 ((basis _).coord S v)))
    (S : Finset (Fin (4 * irDim c L))) :
    Tendsto (fun N => (basis _).coord S (packet7C3QuarterTurnMap hc hL (V N))) atTop
      (𝓝 ((basis _).coord S (packet7C3QuarterTurnMap hc hL v))) := by
  let B := basis (irDim c L)
  let f := (B.coord S).comp (packet7C3QuarterTurnMap hc hL).toLinearMap
  have he (x : Alg (irDim c L)) : f x = ∑ U, B.coord U x * f (B U) := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  change Tendsto (fun N => f (V N)) atTop (𝓝 (f v))
  rw [he v]
  exact (tendsto_finsetSum Finset.univ fun U _ => (hV U).mul_const (f (B U))).congr
    (fun N => (he (V N)).symm)

/-- The actual fixed-period C.3 ordinary history is invariant under the
quarter-turn at every depth, using its recomputed scalar ratios. -/
theorem packet7C3NativePotential_quarterTurn (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let hc : 0 < c := by
      have hs : 0 < c / 2 := (packet7C3_selectedTopCarrier G).1
      linarith
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L → ∀ j : ℕ,
        let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
        packet7C3QuarterTurnMap hc hL V = V := by
  intro P c hc
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVWeight_ordinary_coord_tendsto G
  refine ⟨γ,hγ,?_⟩
  intro g hg L hL hSide j
  let V k := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g k
  change packet7C3QuarterTurnMap hc hL (V j L) = V j L
  induction j with
  | zero =>
    let X N := logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N)
    have hX := H L hL hSide g hg
    apply (basis (irDim c L)).ext_elem_iff.mpr
    intro S
    have hMap := quarterTurn_coord_tendsto hc hL X (V 0 L) hX S
    have hEq : ∀ᶠ N in atTop, packet7C3QuarterTurnMap hc hL (X N) = X N := by
      filter_upwards [retainedModes_eventually_uv (c := c) hL] with N hcb
      simp only [X, packet7C3QuarterTurnMap, phaseModeMap_logNormalized]
      exact congrArg logNormalized
        (packet7C3QuarterTurnMap_uvWeight P packet7C3UVProfile hc hL packet7Gaussian g N hcb)
    exact tendsto_nhds_unique (hMap.congr' (hEq.mono fun _ h =>
      congrArg ((basis (irDim c L)).coord S) h)) (hX S)
  | succ j ih =>
    let z := P.scalarRatio (limitLocalValues c (V j))
    let step (U : Alg (irDim c L)) :=
      logNormalized (partialWick (P.shellCovariance c L j z)
        (expTrunc (substitute (gmt20NativeShellInput P c L z U))))
    change packet7C3QuarterTurnMap hc hL (step (V j L)) = step (V j L)
    exact (packet7C3QuarterTurnMap_nativeShell P hc hL j z (V j L)).trans (congrArg step ih)

/-- The prepared quadratic vanishes on the actual C.3 history wherever
its incoming local values converge in volume. -/
theorem packet7C3Native_preparedQuadratic_zero_of_converge (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ∀ j : ℕ,
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
      let a := limitLocalValues c V
      let z := P.scalarRatio a
      let U L := gmt20NativeShellInput P c L z (V L)
      let b := limitLocalValues c U
      LocalValuesConverge c V → LocalValuesConverge c U ∧ b.nu = 0 ∧
        b.grad = 0 ∧ b.quartic = a.quartic / (1+z)^2 := by
  intro P c
  obtain ⟨r, hr, H⟩ := packet7C3NativePotential_quarterTurn G
  obtain ⟨s, hs, Hprep⟩ := packet7C3Native_preparedLocalValues_of_converge G
  have hc2 : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  have hc : 0 < c := by linarith
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro g hg j V a z U b hV
  obtain ⟨hU, hν, hgrad, hquartic⟩ := Hprep g (hg.trans_le (min_le_right _ _)) j hV
  have hFinite : ∀ᶠ L : ℝ in atTop,
      ((finiteLocalValues c L (V L)).grad 1).1 =
        -Complex.I * ((finiteLocalValues c L (V L)).grad 1).2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/(c/2))] with L hL hside
    have hSide : 1 ≤ (c/2)*L := by
      simpa only [mul_comm] using (div_le_iff₀ hc2).mp hside
    have hInv : packet7C3QuarterTurnMap hc hL (V L) = V L :=
      H g (hg.trans_le (min_le_left _ _)) L hL hSide j
    have h := packet7C3FiniteGrad_first_of_quarterTurn c L (V L) 1 (fun n _ => by
      simpa only [hInv] using packet7C3QuarterTurnMap_twoPointKernel hc hL (V L) n 1)
    simpa only [Units.val_one, Int.cast_one, mul_one] using h
  obtain ⟨y, hy⟩ := hV.2.2.1 1
  have hFirst : (a.grad 1).1 = -Complex.I * (a.grad 1).2 :=
    ((hy.const_mul _).congr' (hFinite.mono fun _ h => h.symm)).limUnder_eq.trans
      (congrArg (fun q : ℂ => -Complex.I * q) hy.limUnder_eq).symm
  have hScale : (P.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne'
  have hSlope : (a.grad 1).1 = z * Complex.I * P.sqrtDisc := by
    rw [hFirst]
    unfold z scalarRatio
    field_simp [hScale]
    <;> ring
  refine ⟨hU, hν, ?_, hquartic⟩
  rw [hgrad, hSlope, sub_self, zero_div]
  rfl

/-- The prepared action has only the normalized quartic and the full
local-subtracted remainder at each period once the scalar ratio is invertible.
The subtractions use the incoming plane local values at the same depth. -/
theorem packet7C3Native_prepared_eq_quarticAndRemainder_of_converge
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ∀ j : ℕ,
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
      let a := limitLocalValues c V
      let z := P.scalarRatio a
      LocalValuesConverge c V → 1 + z ≠ 0 → ∀ L : ℝ,
        gmt20NativeShellInput P c L z (V L) =
          (a.quartic / (1+z)^2) • localQuartic c L +
          rescaleEven (1+z)⁻¹ (V L - localValuesPolynomial c L a) := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := packet7C3Native_preparedQuadratic_zero_of_converge G
  have hc : 0 < c := by
    have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
    linarith
  refine ⟨γ,hγ,?_⟩
  intro g hg j V a z hV hz L
  obtain ⟨_, hMass, hGrad, _⟩ := H g hg j hV
  obtain ⟨_, hν, hFirst, hSecond, _, _⟩ :=
    packet7C3Prepared_limitLocalValues_of_converge P c hc V hV
  have hm : a.nu = 0 := by
    funext w
    have h := (hν w).symm.trans (congrFun hMass w)
    exact (div_eq_zero_iff.mp h).resolve_right hz
  have hgrad : a.grad = fun w : ℤˣ =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc) := by
    funext w
    have h := congrFun hGrad w
    have h₁ := (hFirst w).symm.trans (congrArg Prod.fst h)
    have h₂ := (hSecond w).symm.trans (congrArg Prod.snd h)
    refine Prod.ext (sub_eq_zero.mp ((div_eq_zero_iff.mp h₁).resolve_right hz)) ?_
    change (a.grad w).2 = -z * ((w : ℤ) : ℂ) * P.sqrtDisc
    simpa only [neg_mul] using
      (eq_neg_iff_add_eq_zero.mpr ((div_eq_zero_iff.mp h₂).resolve_right hz))
  have hk : localQuadratic c L a.nu
      (a.grad - fun w : ℤˣ => (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc)) = 0 := by
    rw [hm, hgrad, sub_self]
    simp only [localQuadratic, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add,
      zero_smul, Finset.sum_const_zero, smul_zero]
  have h := packet7C3Prepared_eq_localAndRemainder P c L (V L) a
  dsimp only at h
  rw [hk, smul_zero, add_zero] at h
  exact h

end TiltedIsing.Impl.Reference
