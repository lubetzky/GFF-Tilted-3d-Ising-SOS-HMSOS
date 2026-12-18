-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import all TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.Reference.C3QuarticShellLogTransport
import Mathlib.Tactic

/-! # Coordinates on which the native shell targets vanish

At every positive depth the ordinary shell input and the one-source
potential of the native run have no scalar coordinate, no coordinate
containing a fluctuation-block generator, and, on the selected run,
no coordinate with a nontrivial retained translation character. The
last statement for the source potential uses that the bare source is
the zero-momentum bilinear, so the whole one-source history is
translation invariant. -/

public section

open Filter
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-! ### Diagonal rescalings -/

private theorem scalarPart_torus {m : ℕ} (lam : Fin (4*m) → ℂ) (Y : Alg m) :
    scalarPart (torus lam Y) = scalarPart Y := by
  change (basis m).coord ∅ _ = (basis m).coord ∅ _
  simp only [Module.Basis.coord_apply, repr_torus, Finset.prod_empty, one_mul]

/-- A diagonal rescaling commutes with the logarithmic insertion. -/
theorem torus_gmt20NativeLogInsertion {m : ℕ} (lam : Fin (4*m) → ℂ) (W dW : Alg m) :
    torus lam (gmt20NativeLogInsertion W dW) =
      gmt20NativeLogInsertion (torus lam W) (torus lam dW) := by
  have hI : ∀ X : Alg m, torus lam X - algebraMap ℂ (Alg m) (scalarPart X) =
      torus lam X - algebraMap ℂ (Alg m) (scalarPart (torus lam X)) := fun X => by
    rw [scalarPart_torus]
  unfold gmt20NativeLogInsertion
  dsimp only
  rw [map_sub, AlgHom.commutes, hI]
  simp only [map_mul, map_smul, map_sum, map_pow, map_sub, map_one, scalarPart_torus]

private theorem coord_eq_zero_of_torus_fixed {m : ℕ} (lam : Fin (4*m) → ℂ) (Y : Alg m)
    (hY : torus lam Y = Y) (u : Finset (Fin (4*m))) (hu : (∏ i ∈ u, lam i) ≠ 1) :
    (basis m).coord u Y = 0 := by
  have h := congrArg (fun Z => (basis m).repr Z u) hY
  simp only [repr_torus] at h
  rw [Module.Basis.coord_apply]
  have h' : ((∏ i ∈ u, lam i) - 1) * (basis m).repr Y u = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hu)

/-- The scalar part of a logarithmic insertion is zero. -/
theorem scalarPart_gmt20NativeLogInsertion {m : ℕ} (W dW : Alg m) :
    scalarPart (gmt20NativeLogInsertion W dW) = 0 := by
  unfold gmt20NativeLogInsertion
  simp only [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, scalarPart_one, smul_eq_mul,
    mul_one, sub_self]

/-! ### The field block -/

section PhiBlock

variable {m : ℕ}

private noncomputable def phiProjection (m : ℕ) : Alg m →ₐ[ℂ] Alg m := by
  classical
  exact torus fun l => if InPhiBlock l then 1 else 0

private theorem phiProjection_phiEmbed (Y : Grassmann.Algebra m) :
    phiProjection m (phiEmbed Y) = phiEmbed Y := by
  classical
  rw [← (monomialBasis _).sum_repr Y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [map_smul, phiEmbed_monomialBasis, phiProjection, torus_basis]
  rw [Finset.prod_eq_one, one_smul]
  intro l hl
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hl
  exact ite_eq_left k.isLt

private theorem phiProjection_rescale (a : ℂ) (V : Alg m) :
    phiProjection m (rescaleEven a V) = rescaleEven a (phiProjection m V) := by
  unfold phiProjection
  exact torus_rescale _ a V

private theorem phiProjection_log (V : Alg m) :
    phiProjection m (logNormalized V) = logNormalized (phiProjection m V) := by
  unfold phiProjection
  exact (packet7C3_logNormalized_torus _ V).symm

private theorem phiProjection_logInsertion (W dW : Alg m) :
    phiProjection m (gmt20NativeLogInsertion W dW) =
      gmt20NativeLogInsertion (phiProjection m W) (phiProjection m dW) := by
  unfold phiProjection
  exact torus_gmt20NativeLogInsertion _ W dW

private theorem phiProjection_partialWick (C : Fin m → ℂ) (Y : Alg m) :
    phiProjection m (partialWick C Y) = partialWick C Y := by
  rw [partialWick_eq_external]
  exact phiProjection_phiEmbed _

private theorem coord_eq_zero_of_phiProjection_fixed (Y : Alg m)
    (hY : phiProjection m Y = Y) (u : Finset (Fin (4*m))) (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis m).coord u Y = 0 := by
  classical
  refine coord_eq_zero_of_torus_fixed _ Y hY u ?_
  push Not at hu
  obtain ⟨l, hl, h⟩ := hu
  rw [Finset.prod_eq_zero hl (ite_eq_right h)]
  exact zero_ne_one

private theorem phiProjection_phiMode (c L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    phiProjection (irDim c L) (phiMode c L p n w) = phiMode c L p n w := by
  classical
  unfold phiMode
  split_ifs
  · have hp (a : Fin (irDim c L)) : InPhiBlock (phiIdx a p) := by
      have ha := a.isLt
      cases p <;> simp only [InPhiBlock,phiIdx,Bool.false_eq_true,ite_false,ite_true] <;> omega
    simp only [phiProjection, phi, torus_gen, hp, ite_true, one_smul]
  · exact map_zero _

private theorem phiProjection_shellInput (P : GMT20Parameters) (c L : ℝ) (ζ : ℂ)
    (V : Alg (irDim c L)) (hV : phiProjection _ V = V) :
    phiProjection _ (gmt20NativeShellInput P c L ζ V) = gmt20NativeShellInput P c L ζ V := by
  unfold gmt20NativeShellInput
  rw [phiProjection_rescale, map_sub, hV]
  congr 2
  simp only [localQuadratic, map_smul, map_sum, map_mul, phiProjection_phiMode]

end PhiBlock

/-- **Field block of the ordinary shell input.** At every positive depth
the shell input has no coordinate containing a fluctuation-block
generator. -/
theorem coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi
    (D : AdaptedInfraredCutoffData) (g ζ : ℂ) (L : ℝ) (j : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis _).coord u (gmt20NativeShellInput (packet7C3Parameters D) (packet7InitialRadius D) L
      ζ (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g (j+1) L)) = 0 := by
  refine coord_eq_zero_of_phiProjection_fixed _ (phiProjection_shellInput _ _ _ _ _ ?_) u hu
  change phiProjection _ (logNormalized (partialWick _ _)) = logNormalized (partialWick _ _)
  rw [phiProjection_log, phiProjection_partialWick]

/-- **Field block of the source potential.** At every positive depth the
one-source potential has no coordinate containing a fluctuation-block
generator. -/
theorem coord_gmt20NativeSourcePotential_succ_eq_zero_of_not_all_phi
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) (ω₁ ω₂ : ℤˣ) (j : ℕ) (L : ℝ) (u : Finset (Fin (4*irDim c L)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis _).coord u (gmt20NativeSourcePotential P χUV c v g ω₁ ω₂ (j+1) L) = 0 := by
  refine coord_eq_zero_of_phiProjection_fixed _ ?_ u hu
  change phiProjection _ (gmt20NativeLogInsertion (partialWick _ _) (partialWick _ _)) =
    gmt20NativeLogInsertion (partialWick _ _) (partialWick _ _)
  rw [phiProjection_logInsertion, phiProjection_partialWick, phiProjection_partialWick]

/-- **Scalar part of the ordinary shell input.** At depth `j+1` the shell
input has zero scalar coordinate when the depth-`j` vacuum is nonzero. -/
theorem scalarPart_gmt20NativeShellInput_succ
    (D : AdaptedInfraredCutoffData) (g ζ : ℂ) (L : ℝ) (j : ℕ)
    (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    scalarPart (gmt20NativeShellInput (packet7C3Parameters D) (packet7InitialRadius D) L
      ζ (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g (j+1) L)) = 0 := by
  have hv : scalarPart (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g (j+1) L) = 0 := scalarPart_logNormalized hVac
  unfold gmt20NativeShellInput
  simp only [scalarPart_rescaleEven, map_sub, hv, localQuadratic, map_smul, map_sum,
    scalarPart_mul, scalarPart_phiMode, zero_mul, smul_zero, Finset.sum_const_zero, sub_zero]

/-- **Scalar part of the source potential.** At every positive depth the
one-source potential has zero scalar coordinate. -/
theorem scalarPart_gmt20NativeSourcePotential_succ
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) (ω₁ ω₂ : ℤˣ) (j : ℕ) (L : ℝ) :
    scalarPart (gmt20NativeSourcePotential P χUV c v g ω₁ ω₂ (j+1) L) = 0 :=
  scalarPart_gmt20NativeLogInsertion _ _

/-! ### Translations -/

private theorem translate_partialWick (c L T : ℝ) (z : ℝ × ℝ) (C : Fin (irDim c L) → ℂ)
    (X : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (partialWick C X) =
      partialWick C (nativeOrdinaryTranslate c L T z X) := by
  unfold nativeOrdinaryTranslate translationWeights
  exact charge_partialWick _ (fun _ => translationPhase_ne_zero _ _ _) C X

private theorem translate_substitute (c L T : ℝ) (z : ℝ × ℝ) (X : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (substitute X) =
      substitute (nativeOrdinaryTranslate c L T z X) := by
  unfold nativeOrdinaryTranslate translationWeights
  exact charge_substitute _ X

private theorem translate_expTrunc_substitute (c L T : ℝ) (z : ℝ × ℝ) (X : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (expTrunc (substitute X)) =
      expTrunc (substitute (nativeOrdinaryTranslate c L T z X)) := by
  unfold expTrunc
  simp only [map_sum, map_smul, map_pow, translate_substitute]

private theorem translate_rescale (c L T : ℝ) (z : ℝ × ℝ) (a : ℂ) (X : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (rescaleEven a X) =
      rescaleEven a (nativeOrdinaryTranslate c L T z X) :=
  charge_rescale _ a X

private theorem translate_logInsertion (c L T : ℝ) (z : ℝ × ℝ) (W dW : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (gmt20NativeLogInsertion W dW) =
      gmt20NativeLogInsertion (nativeOrdinaryTranslate c L T z W)
        (nativeOrdinaryTranslate c L T z dW) :=
  torus_gmt20NativeLogInsertion _ W dW

private theorem translate_uvInsertion (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    (L T : ℝ) (z : ℝ × ℝ) (N : ℤ) (ω₁ ω₂ : ℤˣ) :
    nativeOrdinaryTranslate (gmt20NativeUVRadius N) L T z
        (gmt20NativeUVInsertion P profile L N ω₁ ω₂) =
      gmt20NativeUVInsertion P profile L N ω₁ ω₂ := by
  unfold gmt20NativeUVInsertion
  simp only [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs
  · exact map_zero _
  · rw [map_mul, nativeOrdinaryTranslate_phiMode, nativeOrdinaryTranslate_phiMode]
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_mul_smul_comm,
      mul_inv_cancel₀ (translationPhase_ne_zero T z _), one_smul]

private theorem translate_sourceUVTerm (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (N : ℤ)
    (T : ℝ) (z : ℝ × ℝ) (ω₁ ω₂ : ℤˣ) (hb : c ≤ gmt20NativeUVRadius N) :
    let weight := expTrunc (substitute (gmt20NativeUVVertex P profile v g L N))
    let marked := weight * substitute (gmt20NativeUVInsertion P profile L N ω₁ ω₂)
    let dW := gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (partialWick (gmt20NativeUVCovariance P profile c L N) marked)
    let Y := gmt20NativeLogInsertion (gmt20NativeUVWeight P profile c v g L N) dW
    nativeOrdinaryTranslate c L T z Y = Y := by
  intro weight marked dW Y
  let b := gmt20NativeUVRadius N
  have hsub : irModes c L ⊆ irModes b L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hb.trans (le_planeNorm_of_not_mem_irModes
      (hc.trans_le hb) hL hm))) (Finset.mem_filter.mp hn).2
  have hW : nativeOrdinaryTranslate c L T z (gmt20NativeUVWeight P profile c v g L N) =
      gmt20NativeUVWeight P profile c v g L N := by
    change nativeOrdinaryTranslate c L T z (gmt20NativeRestrictModes b c L _) =
      gmt20NativeRestrictModes b c L _
    rw [nativeOrdinaryTranslate_restrict b c L T z hsub, nativeOrdinaryTranslate_integral,
      nativeOrdinaryTranslate_vertex]
  have hdW : nativeOrdinaryTranslate c L T z dW = dW := by
    change nativeOrdinaryTranslate c L T z (gmt20NativeRestrictModes b c L _) =
      gmt20NativeRestrictModes b c L _
    rw [nativeOrdinaryTranslate_restrict b c L T z hsub, translate_partialWick, map_mul,
      translate_expTrunc_substitute, nativeOrdinaryTranslate_vertex, translate_substitute,
      translate_uvInsertion]
  change nativeOrdinaryTranslate c L T z (gmt20NativeLogInsertion _ dW) = _
  rw [translate_logInsertion, hW, hdW]

private theorem translate_sourceUV (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ)
    (T : ℝ) (z : ℝ × ℝ) (ω₁ ω₂ : ℤˣ) :
    nativeOrdinaryTranslate c L T z (gmt20NativeSourcePotential P profile c v g ω₁ ω₂ 0 L) =
      gmt20NativeSourcePotential P profile c v g ω₁ ω₂ 0 L := by
  rw [gmt20NativeSourcePotential.eq_1]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  change _ • torus (translationWeights c L T z) (basis _ S) = _
  rw [torus_basis, smul_smul]
  by_cases hS : (∏ i ∈ S, translationWeights c L T z i) = 1
  · rw [hS, mul_one]
  · have hlim : ∀ᶠ N : ℤ in atTop,
        (basis _).repr (gmt20NativeLogInsertion (gmt20NativeUVWeight P profile c v g L N)
          (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
            (partialWick (gmt20NativeUVCovariance P profile c L N)
              (expTrunc (substitute (gmt20NativeUVVertex P profile v g L N)) *
                substitute (gmt20NativeUVInsertion P profile L N ω₁ ω₂))))) S = 0 := by
      filter_upwards [eventually_le_nativeUVRadius c] with N hN
      have h := coord_eq_zero_of_torus_fixed (translationWeights c L T z) _
        (translate_sourceUVTerm P profile hc hL v g N T z ω₁ ω₂ hN) S hS
      rwa [Module.Basis.coord_apply] at h
    have h0 := (tendsto_const_nhds (x := (0 : ℂ))).congr' (EventuallyEq.symm hlim)
    rw [h0.limUnder_eq]
    simp

private theorem translate_sourcePotential (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ)
    (T : ℝ) (z : ℝ × ℝ) (ω₁ ω₂ : ℤˣ)
    (hX : ∀ (j : ℕ) (ζ : ℂ), nativeOrdinaryTranslate c L T z
        (gmt20NativeShellInput P c L ζ (gmt20NativePotential P profile c v g j L)) =
      gmt20NativeShellInput P c L ζ (gmt20NativePotential P profile c v g j L)) (j : ℕ) :
    nativeOrdinaryTranslate c L T z (gmt20NativeSourcePotential P profile c v g ω₁ ω₂ j L) =
      gmt20NativeSourcePotential P profile c v g ω₁ ω₂ j L := by
  induction j with
  | zero => exact translate_sourceUV P profile hc hL v g T z ω₁ ω₂
  | succ j ih =>
    rw [gmt20NativeSourcePotential.eq_2]
    simp only []
    rw [translate_logInsertion, translate_partialWick, translate_partialWick, map_mul,
      translate_expTrunc_substitute, hX, translate_substitute, translate_rescale, ih]

/-- **Translation support of the selected native targets.** On a disc of
couplings and for every side length at least one block, every coordinate
of the ordinary shell input and of the one-source potential on a set of
field-block generators with a nontrivial retained translation character
is zero, at every depth. -/
theorem selectedNativeTargets_coord_eq_zero_of_nonneutral
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart M i
      let P := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (T : ℝ) (u : Finset (Fin (4*irDim c L))),
        (∀ l ∈ u, InPhiBlock l) →
        (¬ ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
        (∀ (j : ℕ) (ζ : ℂ), (basis _).coord u (gmt20NativeShellInput P c L ζ
          (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)) = 0) ∧
        (∀ (ω₁ ω₂ : ℤˣ) (j : ℕ), (basis _).coord u
          (gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g ω₁ ω₂ j L) = 0) := by
  obtain ⟨d, hd, H⟩ := selectedOrdinaryInput_translate M
  refine ⟨d, hd, ?_⟩
  intro i g hg D P c L hL hSide T u hPhi hNeutral
  have hX := H i g hg L hL hSide
  have hc : 0 < c := packet7Radius_pos D
  have hne (Y : Alg (irDim c L)) (hY : ∀ z, nativeOrdinaryTranslate c L T z Y = Y) :
      (basis _).coord u Y = 0 := by
    by_contra h
    exact hNeutral (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c L T Y hY u hPhi h)
  refine ⟨fun j ζ => hne _ fun z => hX j ζ T z, fun ω₁ ω₂ j => hne _ fun z => ?_⟩
  exact translate_sourcePotential P packet7C3UVProfile hc hL packet7Gaussian g T z ω₁ ω₂
    (fun j ζ => hX j ζ T z) j

end TiltedIsing.Impl.Reference.Packet7R1
