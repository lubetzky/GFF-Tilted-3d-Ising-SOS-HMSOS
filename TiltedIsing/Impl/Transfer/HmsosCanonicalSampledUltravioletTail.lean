-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedHistories
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkTails
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusReserve
import Mathlib.Tactic

/-! # Source-rooted size tails on the sampled ultraviolet site series -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical Grassmann Lozenge RG
open scoped ENNReal NNReal

/-- The indicator row of the physical source endpoints has mass exactly
the number of distinct quotient source endpoints. -/
private theorem sampledUV_sourceLeg_tsum {T : RGTorusShape}
    (S : Finset (RGTorusEdgeOrbit T)) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      if x ∈ rgTorusEdgeFamilySupport S then (1 : ℝ≥0∞) else 0) =
      ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := rgTorusEdgeFamilySupport S)]
  · simp
  · intro x hx
    simp [hx]

/-- At least one entry of the source-endpoint row is present on a tuple
with a nonzero marked coefficient. This also applies to the vacuum
coordinate of the tuple. -/
private theorem sampledUV_one_le_sourceLeg {T : RGTorusShape}
    {S : Finset (RGTorusEdgeOrbit T)} {r : ℕ}
    (p : Fin (r + 1) → TorusFirstTreesInput T S) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e ∉ S, A e = 0)
    (hm : hmsosSampledUVTupleSource p A ≠ hmsosSampledUVTupleSource p 0) :
    (1 : ℝ≥0∞) ≤ ∑ v, ∑ x ∈ torusFirstTreesInputSupport (p v),
      if x ∈ rgTorusEdgeFamilySupport S then 1 else 0 := by
  obtain ⟨v, e, he, _, _, hsub⟩ := hmsosSampledUVTupleSource_exists_root_of_ne p A hA hm
  have hmem : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hroot : e.1.1 ∈ rgTorusEdgeFamilySupport S := Finset.mem_biUnion.mpr ⟨e, he, hmem⟩
  calc
    (1 : ℝ≥0∞) ≤ ∑ x ∈ torusFirstTreesInputSupport (p v),
        if x ∈ rgTorusEdgeFamilySupport S then 1 else 0 := by
      simpa only [hroot, ite_true] using
        (Finset.single_le_sum
          (f := fun x => if x ∈ rgTorusEdgeFamilySupport S then (1 : ℝ≥0∞) else 0)
          (fun _ _ => bot_le) (hsub hmem))
    _ ≤ _ := Finset.single_le_sum
      (f := fun j => ∑ x ∈ torusFirstTreesInputSupport (p j),
        if x ∈ rgTorusEdgeFamilySupport S then (1 : ℝ≥0∞) else 0)
      (fun _ _ => bot_le) (Finset.mem_univ v)

/-- The support-tree sum with a size reserve bounds the absolute sampled
UV rows that are supported on large tuples. The marked coefficient is
rooted at the physical source endpoints even for the empty coordinate. A
nonnegative real profile dominates all complex amplitudes in its polydisc.
The tuple majorant is evaluated at that profile and the activity and size
reserve are independent of the amplitude. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVMarkedSizeTail_le_of_rootedReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (S : Finset (RGTorusEdgeOrbit T)) (R : RGTorusEdgeOrbit T → ℝ)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T)))
    (activity : TorusFirstTreesInput T S → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x) (η : ℝ) (hη : 0 ≤ η) (δ : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) *
        activity p) k x ≤ δ)
    (htuple : ∀ (r : ℕ) (p : Fin (r + 1) → TorusFirstTreesInput T S),
      ENNReal.ofReal (‖hmsosSampledUVTupleSource p (fun e => (R e : ℂ))‖ *
        ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P ⟨r,p⟩ U‖) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
        ((r + 1).factorial : ℝ≥0∞))
    (large : FirstTreeInputTupleIndex (TorusFirstTreesInput T S) → Prop) (m : ℝ)
    (hlarge : ∀ i, large i → m ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ))
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e ∉ S, A e = 0) (hR : ∀ e, ‖A e‖ ≤ R e) :
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S),
      if large i then ENNReal.ofReal ‖(hmsosSampledUVTupleSource i.2 A -
        hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-η * m)) *
        (δ * ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞)) := by
  let leg (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
    if x ∈ rgTorusEdgeFamilySupport S then 1 else 0
  have hcomm : (∑' x, leg x) = ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞) :=
    sampledUV_sourceLeg_tsum S
  rw [← hcomm]
  refine le_trans ?_ (torusFirstTrees_sizeTail_le_of_reservedRooted
    torusFirstTreesInputSupport activity k hk leg η m hη δ hroot)
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun r => ?_
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with hp hs
  · by_cases hm : hmsosSampledUVTupleSource p A = hmsosSampledUVTupleSource p 0
    · simp [hm]
    have hleg := sampledUV_one_le_sourceLeg p A hA hm
    have hsat := (hmsosSampledUVTupleSource_sub_zero_norm_le p A R hR).trans
      (sub_le_self _ (norm_nonneg _))
    rw [norm_mul]
    calc
      _ ≤ ENNReal.ofReal (‖hmsosSampledUVTupleSource p (fun e => (R e : ℂ))‖ *
          ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P ⟨r,p⟩ U‖) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsat (norm_nonneg _))
      _ ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
          ((r + 1).factorial : ℝ≥0∞) := htuple r p
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_right_comm _ _ ((↑(r + 1).factorial : ℝ≥0∞)⁻¹)]
        exact le_mul_of_one_le_right' (show 1 ≤ ∑ i, ∑ x ∈
          torusFirstTreesInputSupport (p i), leg x from hleg)
  · exact (hs (hlarge ⟨r,p⟩ hp)).elim
  · exact bot_le
  · exact bot_le

/-- Large physical interaction inputs cost an exponential in the torus
scale. Absolute convergence and the bound concern the centered,
signed ultraviolet rows at a projected planar source. The factor
counting source endpoints is at most twice the original source-set
cardinality, including if the quotient identifies some of its edges.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVMarkedExceptional_le_of_rootedReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (E : Finset CoefficientRgEdge) (ρ : ℝ)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    ∀ (activity : TorusFirstTreesInput T S → ℝ≥0∞)
      (k : QuotientHexVertex (rgPeriodLattice T.basis) →
        QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞),
    (∀ x z, k x z = k z x) →
    ∀ (η : ℝ), 0 ≤ η → ∀ (δ : ℝ≥0),
    (∀ x, firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) *
        activity p) k x ≤ δ) →
    (∀ (r : ℕ) (p : Fin (r + 1) → TorusFirstTreesInput T S),
      ENNReal.ofReal (‖hmsosSampledUVTupleSource p
        (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)))‖ *
        ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P ⟨r,p⟩ U‖) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
        ((r + 1).factorial : ℝ≥0∞)) →
    ∀ (a : ℝ) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ ρ →
      let Aₜ := torusFirstStepProjectSources T E A
      let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :=
        if ∃ v Q, i.2 v = Sum.inl Q ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize Q : ℝ) then
          (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U
        else 0
      Summable (fun i => ‖term i‖) ∧
        ‖∑' i, term i‖ ≤ Real.exp (-(2 * η * a * (T.scale : ℝ))) * (δ * (2 * (E.card : ℝ))) := by
  intro S activity k hk η hη δ hroot htuple a A hA Aₜ term
  let q : E → RGTorusEdgeOrbit T := fun e => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)
  let R (e : RGTorusEdgeOrbit T) := ∑ x : E, if q x = e then ρ else 0
  have hR (e : RGTorusEdgeOrbit T) : ‖Aₜ e‖ ≤ R e := by
    unfold Aₜ torusFirstStepProjectSources R
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : q x = e
    · simpa [q, hx] using (norm_le_pi_norm A x).trans hA
    · have hx' : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge x.val) ≠ e := hx
      simp [hx, hx']
  have hprofile : (fun e => (R e : ℂ)) =
      torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)) := by
    funext e
    unfold R torusFirstStepProjectSources
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q x = e <;> simp_all [q]
  have hsupport (e : RGTorusEdgeOrbit T) (he : e ∉ S) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    have hx : q x ≠ e := fun h => he (Finset.mem_image.mpr ⟨x.val, x.property, h⟩)
    simp [q] at hx
    simp [hx]
  let large (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :=
    ∃ v Q, i.2 v = Sum.inl Q ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize Q : ℝ)
  have hsize (i) (hi : large i) :
      2 * (a * (T.scale : ℝ)) ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) :=
    torusFirstTrees_inputSupport_sum_ge_of_pattern i _ hi
  have htail := hmsosSampledUVMarkedSizeTail_le_of_rootedReserve F β ξ T hT w y P S R U
    activity k hk η hη (δ : ℝ≥0∞) hroot (by simpa only [hprofile] using htuple)
    large (2 * (a * (T.scale : ℝ))) hsize Aₜ hsupport hR
  have hsum : (∑' i, ‖term i‖ₑ) ≤
      ENNReal.ofReal (Real.exp (-η * (2 * (a * (T.scale : ℝ))))) *
        ((δ : ℝ≥0∞) * ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞)) := by
    refine le_trans (le_of_eq (tsum_congr fun i => ?_)) htail
    by_cases hi : large i
    · have hi' : ∃ v Q, i.2 v = Sum.inl Q ∧
          a * (T.scale : ℝ) ≤ (rgTorusPatternSize Q : ℝ) := hi
      simp only [term, ite_eq_left hi, ite_eq_left hi', ofReal_norm]
    · have hi' : ¬ ∃ v Q, i.2 v = Sum.inl Q ∧
          a * (T.scale : ℝ) ≤ (rgTorusPatternSize Q : ℝ) := hi
      simp only [term, ite_eq_right hi, ite_eq_right hi', enorm_zero]
  have hfinite : ENNReal.ofReal (Real.exp (-η * (2 * (a * (T.scale : ℝ))))) *
      ((δ : ℝ≥0∞) * ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _))
  have hs := tsum_enorm_ne_top_iff_summable_norm.mp (ne_top_of_le_ne_top hfinite hsum)
  have hcard : (rgTorusEdgeFamilySupport S).card ≤ 2 * E.card := by
    calc
      (rgTorusEdgeFamilySupport S).card ≤ S.card * 2 :=
        Finset.card_biUnion_le_card_mul S _ 2 (fun e _ => Finset.card_le_two)
      _ ≤ E.card * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
      _ = 2 * E.card := Nat.mul_comm _ _
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  have hb := ENNReal.toReal_mono hfinite hsum
  rw [show (∑' i, ‖term i‖ₑ).toReal = ∑' i, ‖term i‖ by
    simp only [← ofReal_norm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)]] at hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.coe_toReal, ENNReal.toReal_natCast] at hb
  refine hb.trans ?_
  rw [show -η * (2 * (a * (T.scale : ℝ))) = -(2 * η * a * (T.scale : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) δ.coe_nonneg) (Real.exp_nonneg _)

end TiltedIsing.Impl.Transfer

end
