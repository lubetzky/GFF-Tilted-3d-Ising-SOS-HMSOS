-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing

/-! # Reanchoring retained native probes with the finite wrap signs -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A readout of an ordered retained word in the original native fields. -/
@[expose] noncomputable def nativeCenteredRetainedRead
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (n : ℕ) (β : Fin n → Bool × Bool) (y : Fin n → ℝ × ℝ) : ℂ :=
  read (ExteriorAlgebra.ιMulti ℂ n
    (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y l)))

/-- Reanchoring an ordered word preserves a translation-invariant
readout when the wrap character is included. The same character
multiplies every surviving exterior coordinate. -/
theorem nativeCenteredRetainedRead_eq_wrap_of_translate
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    {n : ℕ} (β : Fin n → Bool × Bool)
    (hshift : ∀ (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ),
      nativeCenteredRetainedRead c L T a read n β (fun i => y i+z) =
        nativeCenteredRetainedRead c L T a read n β y)
    (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) (anchor : Fin n ⊕ Fin 0) :
    nativeCenteredRetainedRead c L T a read n β (y ∘ Sum.inl) =
      referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
      nativeCenteredRetainedRead c L T a read n β
        (referenceUV_wrapReanchor T anchor y ∘ Sum.inl) := by
  classical
  let img := referenceUV_wrapImages T anchor y
  let u (i : Fin n) := y (.inl i) - y anchor
  let sign (i : Fin n) := referenceDensityTorusImageSign (img (.inl i))
  have hprod : referenceUV_liftSign img = ∏ i, sign i := by
    simp [referenceUV_liftSign, sign]
  have himage (i : Fin n) :
      referenceUV_wrapReanchor T anchor y (.inl i) =
        u i + referenceUV_imageDisplacement T (img (.inl i)) :=
    referenceUV_wrapReanchor_apply_eq_add_image T anchor y (.inl i)
  have htranslate : nativeCenteredRetainedRead c L T a read n β u =
      nativeCenteredRetainedRead c L T a read n β (y ∘ Sum.inl) :=
    by simpa only [u, sub_eq_add_neg, Function.comp_apply] using hshift (y ∘ Sum.inl) (-y anchor)
  have hwrap : nativeCenteredRetainedRead c L T a read n β
      (referenceUV_wrapReanchor T anchor y ∘ Sum.inl) =
      (∏ i, sign i) * nativeCenteredRetainedRead c L T a read n β u := by
    unfold nativeCenteredRetainedRead
    simp only [Function.comp_apply, himage, nativeCenteredRetainedProbe_add_image c L T
      (Fact.out : 0 < T)]
    change read (ExteriorAlgebra.ιMulti ℂ n (fun l => sign l •
      packet7C3RetainedPositionProbe c L T a (β l) (u l))) = _
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
  rw [hprod, hwrap, ← mul_assoc, ← pow_two, ← Finset.prod_pow]
  rw [Finset.prod_eq_one (fun i _ => referenceUV_imageSign_sq _), one_mul, htranslate]

/-- Each finite linear readout is a bounded measurable test at a
fixed degree and period. -/
theorem nativeCenteredRetainedRead_measurable_bounded
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (n : ℕ) (β : Fin n → Bool × Bool) :
    Measurable (nativeCenteredRetainedRead c L T a read n β) ∧
      ∃ B, ∀ y, ‖nativeCenteredRetainedRead c L T a read n β y‖ ≤ B := by
  let m := irDim c L
  let b := Pi.basisFun ℂ (Fin (4*m))
  let F : MultilinearMap ℂ (fun _ : Fin n => Gen m) ℂ :=
    read.compMultilinearMap (ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap
  let Z (y : Fin n → ℝ × ℝ) (i : Fin n) := packet7C3RetainedPositionProbe c L T a (β i) (y i)
  have hF (z : Fin n → Gen m) :
      F z = ∑ k : Fin n → Fin (4*m), (∏ i, z i (k i)) * F (fun i => b (k i)) := by
    conv_lhs => rw [← funext (fun i => b.sum_repr (z i))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, b, Pi.basisFun_repr]
  have hcont : Continuous F := by
    refine (continuous_finsetSum _ fun k _ => ?_).congr (fun z => (hF z).symm)
    exact (continuous_finsetProd _ fun i _ =>
      (continuous_apply (k i)).comp (continuous_apply i)).mul continuous_const
  have hZ : Continuous Z := continuous_pi fun i =>
    (retainedPositionProbe_continuous c L T a (β i)).comp (continuous_apply i)
  choose B hB using (fun i : Fin n => retainedPositionProbe_norm_le c L T a (β i))
  let K := ∑ i : Fin n, max 0 (B i)
  have hK : ∀ y, Z y ∈ Metric.closedBall 0 K := by
    intro y
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => le_max_left _ _))).mpr ?_
    intro i
    exact (hB i (y i)).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (B j)) (Finset.mem_univ i)))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → Gen m) K).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨(hcont.comp hZ).measurable, C, fun y => hC (Z y) (hK y)⟩

/-- The actual outgoing scalar probe is translation invariant in every
retained degree. In degree two it reads the neutral lowest-mode pair. -/
theorem nativeCenteredRetainedRead_outgoing_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (n : ℕ) (β : Fin n → Bool × Bool) (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := nativeOutgoingProbe D g w L (j+1)
    nativeCenteredRetainedRead c L T a read n β (fun l => y l+z) =
      nativeCenteredRetainedRead c L T a read n β y := by
  classical
  intro c T a read
  by_cases h : n = 2
  · subst n
    exact nativeOutgoingProbe_retainedPair_translate D g w hL j hn β y z
  · have hzero (x : Fin n → ℝ × ℝ) : nativeCenteredRetainedRead c L T a read n β x = 0 := by
      let p := irEquiv c L (⟨(0,0),hn⟩,w)
      have hcard : ({phiIdx p true, phiIdx p false} : Finset _).card = 2 :=
        Finset.card_pair (phiIdx_false_lt_true p).ne.symm
      have hw := coord_wedge_eq_zero_of_card_ne
        (fun l => packet7C3RetainedPositionProbe c L T a (β l) (x l))
        {phiIdx p true,phiIdx p false} (2*irDim c L) (by omega)
        (by simpa only [hcard] using Ne.symm h)
      simp only [nativeCenteredRetainedRead, read, nativeOutgoingProbe, nativeSourceProbe,
        dite_eq_left hn, LinearMap.smul_apply, smul_eq_mul]
      change _ * (_ * ((Pi.basisFun ℂ (Fin (4*irDim c L))).ExteriorAlgebra.coord
        {phiIdx p true,phiIdx p false}) _) = 0
      rw [hw, mul_zero, mul_zero]
    rw [hzero, hzero]

end TiltedIsing.Impl.Reference.Packet7R1
