-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageCollisions
public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkReserve
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
import TiltedIsing.Impl.RG.InfraredTorusDistance
import Mathlib.Tactic

/-! # Degree-summed spatial reserve for the pinned-root collisions -/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The planar support tree contains enough length to pay for a nonzero
period from a leg to the pinned root, in the actual reflected Fourier
coordinates of the bulk coefficient. -/
theorem torusFirstStep_rootCollision_supportLength
    {Γ : AddSubgroup HexCoord} {n : ℕ} (q : TorusFirstStepImageRow Γ n)
    (γ : Fin (n + 1) → Γ) {i : Fin (n + 1)}
    (hi : TorusFirstStepRootCollision q i) (N s : ℝ) (hs : 0 ≤ s)
    (hsystole : ∀ p ∈ Γ, p ≠ 0 → N ≤ momentumNorm (p.1, p.2)) :
    let x := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ)
    let v := fun j => firstTreePlanarOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0 x j, q.1 j)
    x i ≠ 0 → Real.sqrt (N * s) ≤ Real.sqrt s * anchoredTreeLength (Finset.univ.image v) := by
  intro x v hne
  have hmem : x i ∈ Γ := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    change (infraredTorusImageEquiv Γ (q.2 i, γ i) : HexCoord ⧸ Γ) = 0
    rw [infraredTorusImageEquiv_quotient, hi.1]
  have hdist := initialEndpoint_stretchedDistance_le_support (Finset.univ.image v)
    (v i.succ) (v 0) (Finset.mem_image_of_mem v (Finset.mem_univ _))
    (Finset.mem_image_of_mem v (Finset.mem_univ _))
  have he : initialEndpoint_stretchedDistance (v i.succ) (v 0) =
      Real.sqrt (momentumNorm ((x i).1, (x i).2)) := by
    simp [initialEndpoint_stretchedDistance, v, firstTreePlanarOccurrence,
      firstTreeOccurrencePosition, selectedPatchFourierCoord, Complex.norm_def,
      Complex.normSq_apply, momentumNorm, pow_two]
  rw [he] at hdist
  calc
    Real.sqrt (N * s) = Real.sqrt s * Real.sqrt N := by rw [mul_comm N s, Real.sqrt_mul hs]
    _ ≤ Real.sqrt s * Real.sqrt (momentumNorm ((x i).1, (x i).2)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsystole _ hmem hne)) (Real.sqrt_nonneg s)
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg s)

/-- Sum the absolute pinned-root collision terms of the actual bulk
tuples over every degree. The reserve comes from the planar support
weight, with the initial-size weight and the two factorial conventions
preserved. The last bound uses the rooted bulk support mass with the
extra spatial exponent spent on winding (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_rootCollision_degreeMass_le_of_rootedSupport
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (Γ : AddSubgroup HexCoord) (b c N s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hsystole : ∀ p ∈ Γ, p ≠ 0 → N ≤ momentumNorm (p.1, p.2))
    (τ : (n : ℕ) → (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n v i γ, ‖τ n v i γ‖ = 1)
    (W : Finset FieldOccurrence → ℝ) (hW : ∀ S, 0 ≤ W S) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let pos (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
      finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ)
    let row (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
      fun j => firstTreePlanarOccurrence
        (Fin.cons (α := fun _ => HexCoord) 0 (pos n q γ) j, q.1 j)
    let value n q (γ : Fin (n + 1) → Γ) (i : I) :=
      (∏ j, τ n q.1 j (γ j)) * torusFirstStepBulkOrderedTuple Q D L M sites (row n q γ) i
    let absolute n q γ (i : I) := if ∃ j, TorusFirstStepRootCollision q j ∧ pos n q γ j ≠ 0 then
      ENNReal.ofReal (W (Finset.univ.image (row n q γ)) *
        Real.exp (b * firstSourceTupleSize i) * ‖value n q γ i‖) else 0
    let reserve (S : Finset FieldOccurrence) :=
      W S * Real.exp (c * Real.sqrt s * anchoredTreeLength S)
    let rooted (S : Finset FieldOccurrence) (i : I) := ENNReal.ofReal
      (reserve S * Real.exp (b * firstSourceTupleSize i) *
        ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
          D.profile.toFun D.cutoff.d.val 1 sites i S‖)
    (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' γ, ∑' i, absolute n q γ i) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (N * s))) *
        ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then ∑' i, rooted S i else 0 := by
  intro I pos row value absolute reserve rooted
  let ε := ENNReal.ofReal (Real.exp (-c * Real.sqrt (N * s)))
  let mass n q γ (i : I) := ENNReal.ofReal
    (reserve (Finset.univ.image (row n q γ)) * Real.exp (b * firstSourceTupleSize i) *
      ‖value n q γ i‖)
  have hpt n q γ i : absolute n q γ i ≤ ε * mass n q γ i := by
    unfold absolute
    split_ifs with h
    · obtain ⟨j, hj, hp⟩ := h
      have hl := torusFirstStep_rootCollision_supportLength q γ hj N s hs hsystole hp
      have he : 1 ≤ Real.exp (-c * Real.sqrt (N * s) +
          c * Real.sqrt s * anchoredTreeLength (Finset.univ.image (row n q γ))) := by
        apply Real.one_le_exp
        have hm := mul_le_mul_of_nonneg_left hl hc
        change c * Real.sqrt (N * s) ≤
          c * (Real.sqrt s * anchoredTreeLength (Finset.univ.image (row n q γ))) at hm
        linarith
      unfold ε mass reserve
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp (-c * Real.sqrt (N * s) +
            c * Real.sqrt s * anchoredTreeLength (Finset.univ.image (row n q γ))) *
            (W (Finset.univ.image (row n q γ)) * Real.exp (b * firstSourceTupleSize i) *
              ‖value n q γ i‖) :=
          le_mul_of_one_le_left
            (mul_nonneg (mul_nonneg (hW _) (Real.exp_nonneg _)) (norm_nonneg _)) he
        _ = _ := by rw [Real.exp_add]; ring
    · exact bot_le
  have hmass := torusFirstStep_bulkImageTuple_degreeSizeMoment_of_rootedSupport
    Q D L M sites Γ b τ hτ reserve (fun S => mul_nonneg (hW S) (Real.exp_nonneg _))
  calc
    _ ≤ ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' γ, ∑' i, ε * mass n q γ i :=
      ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun q =>
        ENNReal.tsum_le_tsum fun γ => ENNReal.tsum_le_tsum (hpt n q γ)) bot_le
    _ = ε * ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' γ, ∑' i, mass n q γ i := by
      simp only [ENNReal.tsum_mul_left]
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass bot_le

/-- On a pinned-root collision row, the actual bulk tuple series and
the zero torus row satisfy the two regular closing equations on
paired copies of the nonzero-period lifts. Its spatial budget counts
both copies of each lifted tuple before either row is summed. -/
theorem torusFirstStep_rootCollision_actualClosing_of_tupleMass
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Grassmann.Algebra (torusFirstStepSiteCount T)) {n : ℕ}
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar (rgPeriodLattice T.basis) ℂ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) {j : Fin (n + 1)}
    (hj : TorusFirstStepRootCollision q j) (c N s : ℝ) (hs : 0 ≤ s)
    (hsystole : ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 → N ≤ momentumNorm (p.1, p.2)) :
    let Γ := rgPeriodLattice T.basis
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let A := (Fin (n + 1) → Γ) × I
    let x (γ : Fin (n + 1) → Γ) := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ)
    let row (γ : Fin (n + 1) → Γ) := fun k => firstTreePlanarOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0 (x γ) k, q.1 k)
    let J := {p : A // x p.1 j ≠ 0}
    let value (p : A) := (∏ k, τ q.1 k (p.1 k)) *
      torusFirstStepBulkOrderedTuple Q D L M sites (row p.1) p.2
    let ℓ (p : J) := Real.sqrt s * anchoredTreeLength (Finset.univ.image (row p.val.1))
    let net : J ⊕ J → HexCoord := Sum.elim (fun _ => 0) (fun p => x p.val.1 j)
    let f : J ⊕ J → ℂ := Sum.elim (fun p => value p.val) (fun p => -value p.val)
    let length : J ⊕ J → ℝ := Sum.elim ℓ ℓ
    Summable (fun p : A => ‖value p‖) →
    Summable (fun p : J => Real.exp (c * ℓ p) * ‖value p.val‖) →
    torusFirstStepImageTorusRow T y terms n q =
      (∑' p, if (net p : HexCoord ⧸ Γ) = 0 then f p else 0) ∧
    torusFirstStepImageBulkRow Γ
      (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val sites) n τ q = (∑' p, if net p = 0 then f p else 0) ∧
    (∀ p, net p ≠ 0 → Real.sqrt (N * s) ≤ length p) ∧
    Summable (fun p => ‖f p‖) ∧
    Summable (fun p => Real.exp (c * length p) * ‖f p‖) ∧
    (∑' p, Real.exp (c * length p) * ‖f p‖) =
      2 * ∑' p : J, Real.exp (c * ℓ p) * ‖value p.val‖ := by
  intro Γ I A x row J value ℓ net f length habs hweight
  let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
    D.profile.toFun D.cutoff.d.val sites
  obtain ⟨ht, hb, hp⟩ :=
    torusFirstStep_imageRows_rootCollision_of_systole T y terms K τ q hj N s hs hsystole
  let period (p : J) : Γ := ⟨x p.val.1 j, (hp p.val.1 p.property).1⟩
  have hlen (p : J) : Real.sqrt (N * s) ≤ ℓ p :=
    torusFirstStep_rootCollision_supportLength q p.val.1 hj N s hs hsystole p.property
  obtain ⟨ht', hb', hr⟩ :=
    torusFirstStep_rootCollision_pairedClosing_of_summable period (fun p => p.property)
      (fun p => value p.val) ℓ c N s hlen (habs.comp_injective Subtype.val_injective) hweight
  refine ⟨ht.trans ht'.symm, ?_, hr⟩
  change torusFirstStepImageBulkRow Γ K n τ q = _
  rw [hb, hb']
  let g (p : A) := if x p.1 j = 0 then 0 else value p
  have hg : Summable (fun p => ‖g p‖) :=
    habs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      by_cases h : x p.1 j = 0 <;> simp [g, h])
  calc
    _ = ∑' p, g p := by
      rw [hg.of_norm.tsum_prod]
      apply tsum_congr
      intro γ
      change (if x γ j = 0 then 0 else
        (∏ k, τ q.1 k (γ k)) * initialEndpoint_orderedSupport K (row γ)) =
          ∑' i : I, g (γ, i)
      by_cases hx : x γ j = 0
      · simp only [g, hx, ite_true, tsum_zero]
      · simp only [g, hx, ite_false, value]
        rw [torusFirstStep_bulkOrdered_eq_tsum_tuples, tsum_mul_left]
    _ = ∑' p : J, value p.val := by
      rw [← tsum_subtype_eq_of_support_subset (f := g)
        (s := {p : A | x p.1 j ≠ 0}) (by
          intro p h
          by_contra hz
          exact h (by simp [g, not_not.mp hz]))]
      exact tsum_congr fun p : J => by simp [g, p.property]

end TiltedIsing.Impl.RG
