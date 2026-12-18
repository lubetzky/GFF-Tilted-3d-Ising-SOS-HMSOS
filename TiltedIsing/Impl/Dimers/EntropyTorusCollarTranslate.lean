-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGridEntropy
public import TiltedIsing.Impl.Dimers.EntropyTorusGridChain
public import TiltedIsing.Impl.Dimers.EntropyTorusMarkovTorus
import Mathlib.Tactic

/-!
# Translation and block-collar entropy bounds on the finite torus

The local matching constraint and contact-collar entropy comparison are transported across
the square-grid tiles (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped BigOperators

private theorem squareTorusTranslatedEndpointEq (n : ℕ)
    (t q r : HexCoord ⧸ squareHoneycombPeriod n) (i j : Fin 3) :
    q - t + QuotientAddGroup.mk (honeycombOffset i) =
        r - t + QuotientAddGroup.mk (honeycombOffset j) ↔
      q + QuotientAddGroup.mk (honeycombOffset i) =
        r + QuotientAddGroup.mk (honeycombOffset j) := by
  constructor
  · intro h
    have h' : q + QuotientAddGroup.mk (honeycombOffset i) - t =
        r + QuotientAddGroup.mk (honeycombOffset j) - t := by
      calc
        q + QuotientAddGroup.mk (honeycombOffset i) - t =
            q - t + QuotientAddGroup.mk (honeycombOffset i) := by abel
        _ = r - t + QuotientAddGroup.mk (honeycombOffset j) := h
        _ = r + QuotientAddGroup.mk (honeycombOffset j) - t := by abel
    have h'' : q + QuotientAddGroup.mk (honeycombOffset i) + (-t) =
        r + QuotientAddGroup.mk (honeycombOffset j) + (-t) := by
      simpa [sub_eq_add_neg] using h'
    exact add_right_cancel h''
  · intro h
    have h' := congrArg (fun z : HexCoord ⧸ squareHoneycombPeriod n => z - t) h
    calc
      q - t + QuotientAddGroup.mk (honeycombOffset i) =
          q + QuotientAddGroup.mk (honeycombOffset i) - t := by abel
      _ = r + QuotientAddGroup.mk (honeycombOffset j) - t := h'
      _ = r - t + QuotientAddGroup.mk (honeycombOffset j) := by abel

/-- Translation commutes with the contact-collar construction, since it preserves both
nonmembership in the block and endpoint-collision equations. -/
theorem squareTorusBlackContactBoundary_map_translate (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (t : HexCoord ⧸ squareHoneycombPeriod n) :
    squareTorusBlackContactBoundary n
        (B.map (squareTorusCoordinateTranslateEquiv n t).toEmbedding) =
      (squareTorusBlackContactBoundary n B).map
        (squareTorusCoordinateTranslateEquiv n t).toEmbedding := by
  classical
  let e := squareTorusCoordinateTranslateEquiv n t
  ext x
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨_, ⟨hxnot, q, hq, i, j, hcontact⟩⟩
    let x₀ := e.symm x
    have hx₀ : e x₀ = x := Equiv.apply_symm_apply e x
    have hxnot₀ : x₀ ∉ B := by
      intro hx₀B
      apply hxnot
      exact Finset.mem_map.mpr ⟨x₀, hx₀B, hx₀⟩
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, hqeq⟩
    have hcontact' : e q₀ + QuotientAddGroup.mk (honeycombOffset i) =
        e x₀ + QuotientAddGroup.mk (honeycombOffset j) := by
      calc
        e q₀ + QuotientAddGroup.mk (honeycombOffset i) =
            q + QuotientAddGroup.mk (honeycombOffset i) :=
          congrArg (fun z => z + QuotientAddGroup.mk (honeycombOffset i)) hqeq
        _ = x + QuotientAddGroup.mk (honeycombOffset j) := hcontact
        _ = e x₀ + QuotientAddGroup.mk (honeycombOffset j) := by rw [hx₀]
    have hcontact₀ : q₀ + QuotientAddGroup.mk (honeycombOffset i) =
        x₀ + QuotientAddGroup.mk (honeycombOffset j) := by
      apply (squareTorusTranslatedEndpointEq n t q₀ x₀ i j).mp
      simpa [e, squareTorusCoordinateTranslateEquiv] using hcontact'
    apply Finset.mem_map.mpr
    refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx₀⟩
    refine ⟨hxnot₀, q₀, hq₀, i, j, hcontact₀⟩
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_filter.mp hx₀ with ⟨_, ⟨hxnot, q₀, hq₀, i, j, hcontact₀⟩⟩
    have hxnot' : e x₀ ∉ B.map e.toEmbedding := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨y, hy, hyeq⟩
      have hyx : y = x₀ := e.injective (hyeq.trans rfl)
      exact hxnot (hyx ▸ hy)
    have hq' : e q₀ ∈ B.map e.toEmbedding :=
      Finset.mem_map.mpr ⟨q₀, hq₀, rfl⟩
    have hcontact' : e q₀ + QuotientAddGroup.mk (honeycombOffset i) =
        e x₀ + QuotientAddGroup.mk (honeycombOffset j) := by
      apply (squareTorusTranslatedEndpointEq n t q₀ x₀ i j).mpr
      exact hcontact₀
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hxnot', e q₀, hq', i, j, by simpa [e] using hcontact'⟩⟩

/-- A translated block has a contact collar of the same size as the original block. -/
theorem squareTorusBlackContactBoundary_card_translate (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (t : HexCoord ⧸ squareHoneycombPeriod n) :
    (squareTorusBlackContactBoundary n
      (B.map (squareTorusCoordinateTranslateEquiv n t).toEmbedding)).card =
      (squareTorusBlackContactBoundary n B).card := by
  rw [squareTorusBlackContactBoundary_map_translate]
  simp

/-- Every translated grid tile loses at most its linear collar cost from full-exterior
conditioning. -/
theorem squareTorusGridConditionalRecordEntropy_ge_rectCollar (n L : ℕ)
    (hL : 0 < L) (w : LiquidHoneycombWeights)
    (ij : Fin ((n + 3) / L) × Fin ((n + 3) / L)) :
    squareTorusConditionalRecordEntropy n w
        (squareTorusGridBlock n L hL ij.1 ij.2)
        ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \
          squareTorusGridBlock n L hL ij.1 ij.2) ≥
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
        (24 * L : ℝ) * Real.log 3 := by
  let B := squareTorusGridBlock n L hL ij.1 ij.2
  have hmarkov := squareTorusConditionalRecordEntropy_fullExterior_eq_contactCollar n w B
  have hlocal := squareTorusConditionalEntropy_block_given_contactCollar_ge
    (n := n) w B
  have hblock : squareTorusRecordEntropy n w B =
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) := by
    exact squareTorusGridBlockEntropy_eq_rect n L hL w ij.1 ij.2
  have hboundary : (squareTorusBlackContactBoundary n B).card ≤ 24 * L := by
    dsimp only [B]
    rw [squareTorusGridBlock_eq_translateRect]
    rw [squareTorusBlackContactBoundary_card_translate]
    exact squareTorusBlackContactBoundary_card_le_rect_perimeter n L
  have hboundReal : ((squareTorusBlackContactBoundary n B).card : ℝ) ≤ 24 * L :=
    by exact_mod_cast hboundary
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [hmarkov]
  calc
    conditionalShannonEntropy (squareTorusBlockContactCollarLaw n w B) ≥
        squareTorusRecordEntropy n w B -
          (squareTorusBlackContactBoundary n B).card * Real.log 3 := hlocal
    _ ≥ squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
          (24 * L : ℝ) * Real.log 3 := by
      rw [hblock]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hboundReal hlog) _

/-- The grid chain rule and the translated-tile collar estimate give the finite-torus entropy
lower bound before normalization (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusMatchingEntropy_ge_gridCollar (n L : ℕ) (hL : 0 < L)
    (w : LiquidHoneycombWeights) :
    squareTorusMatchingEntropy n w ≥
      (((((n + 3) / L : ℕ) : ℝ)^2) *
        (squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
          (24 * L : ℝ) * Real.log 3)) := by
  classical
  let q := (n + 3) / L
  let D := squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
    (24 * L : ℝ) * Real.log 3
  have hsum :
      (∑ ij : Fin q × Fin q,
        squareTorusConditionalRecordEntropy n w
          (squareTorusGridBlock n L hL ij.1 ij.2)
          ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \
            squareTorusGridBlock n L hL ij.1 ij.2)) ≥
        (q : ℝ)^2 * D := by
    calc
      _ ≥ ∑ ij : Fin q × Fin q, D := by
        apply Finset.sum_le_sum
        intro ij hij
        exact squareTorusGridConditionalRecordEntropy_ge_rectCollar n L hL w ij
      _ = (q : ℝ)^2 * D := by
        simp [D, Finset.sum_const, Fintype.card_prod, pow_two]
        ring
  have hchain := squareTorusMatchingEntropy_ge_gridConditionalSum n L hL w
  have hrem : 0 ≤ squareTorusRecordEntropy n w (squareTorusGridRemainder n L hL) := by
    unfold squareTorusRecordEntropy
    exact shannonEntropy_nonneg ((squareTorusMatchingRealMass_probability n w).push _)
  unfold q D at hsum
  linarith [hsum, hchain, hrem]

/-- The normalized finite-volume lower estimate with its exact square-grid tile ratio. -/
theorem squareTorusEntropyPerCell_ge_gridCollar (n L : ℕ) (hL : 0 < L)
    (w : LiquidHoneycombWeights) :
    (((((n + 3) / L : ℕ) : ℝ)^2) / (n + 3 : ℝ)^2) *
        (squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
          (24 * L : ℝ) * Real.log 3) ≤ squareTorusEntropyPerCell n w := by
  have hm : (0 : ℝ) < n + 3 := by positivity
  have hden : 0 < (n + 3 : ℝ)^2 := sq_pos_of_pos hm
  have hcard := squareTorusCoordinate_card n
  have hfinite := squareTorusMatchingEntropy_ge_gridCollar n L hL w
  unfold squareTorusEntropyPerCell
  rw [hcard]
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  apply (le_div_iff₀ hden).2
  have hmul :
      (((((n + 3) / L : ℕ) : ℝ)^2) / (n + 3 : ℝ)^2) *
          (squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
            (24 * L : ℝ) * Real.log 3) * (n + 3 : ℝ)^2 =
        (((((n + 3) / L : ℕ) : ℝ)^2) *
          (squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
            (24 * L : ℝ) * Real.log 3)) := by
    field_simp
  rw [hmul]
  exact hfinite

/-- The plane rectangle is indexed by the same natural coordinate pairs as the torus rectangle.
-/
theorem entropyRectangle_eq_natImage (L : ℕ) :
    entropyRectangle L L =
      ((Finset.range L).product (Finset.range L)).image
        (fun p : ℕ × ℕ => blackVertex ((p.1 : ℤ), (p.2 : ℤ))) := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨p, hp, hpv⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    rcases Finset.mem_Ico.mp hx with ⟨hx0, hxL⟩
    rcases Finset.mem_Ico.mp hy with ⟨hy0, hyL⟩
    let x := p.1.toNat
    let y := p.2.toNat
    have hxc : (x : ℤ) = p.1 := Int.toNat_of_nonneg hx0
    have hyc : (y : ℤ) = p.2 := Int.toNat_of_nonneg hy0
    have hxrInt : (x : ℤ) < (L : ℤ) := by rw [hxc]; exact hxL
    have hyrInt : (y : ℤ) < (L : ℤ) := by rw [hyc]; exact hyL
    have hxr : x < L := by exact_mod_cast hxrInt
    have hyr : y < L := by exact_mod_cast hyrInt
    apply Finset.mem_image.mpr
    refine ⟨(x, y), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hxr, Finset.mem_range.mpr hyr⟩, ?_⟩
    have hcoord : ((x : ℤ), (y : ℤ)) = p := Prod.ext hxc hyc
    exact (congrArg blackVertex hcoord).trans hpv
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, hp, hpv⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hxI : (x : ℤ) ∈ Finset.Ico (0 : ℤ) (L : ℤ) :=
      Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast (Finset.mem_range.mp hx)⟩
    have hyI : (y : ℤ) ∈ Finset.Ico (0 : ℤ) (L : ℤ) :=
      Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast (Finset.mem_range.mp hy)⟩
    apply Finset.mem_image.mpr
    refine ⟨((x : ℤ), (y : ℤ)), Finset.mem_product.mpr ⟨hxI, hyI⟩, ?_⟩
    exact hpv

/-- The quotient rectangle is generated by the same natural coordinate pairs. -/
theorem squareTorusRectBlock_eq_natImage (n L : ℕ) :
    squareTorusRectBlock n L =
      ((Finset.range L).product (Finset.range L)).image
        (fun p : ℕ × ℕ => QuotientAddGroup.mk ((p.1 : ℤ), (p.2 : ℤ))) := by
  simp [squareTorusRectBlock, squareBlockIntegerCoordinates,
    squareBlockCoordinates, Finset.image_image, Function.comp_def]

/-- The coordinate projection from the plane rectangle onto the quotient rectangle. -/
@[expose] noncomputable def squareTorusRectSiteMap (n L : ℕ) :
    entropyRectangle L L → squareTorusRectBlock n L := by
  classical
  intro v
  refine ⟨QuotientAddGroup.mk v.1.1, ?_⟩
  rw [squareTorusRectBlock_eq_natImage]
  rcases Finset.mem_image.mp v.2 with ⟨p, hp, hpv⟩
  rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
  rcases Finset.mem_Ico.mp hx with ⟨hx0, hxL⟩
  rcases Finset.mem_Ico.mp hy with ⟨hy0, hyL⟩
  let x := p.1.toNat
  let y := p.2.toNat
  have hxc : (x : ℤ) = p.1 := Int.toNat_of_nonneg hx0
  have hyc : (y : ℤ) = p.2 := Int.toNat_of_nonneg hy0
  have hxrInt : (x : ℤ) < (L : ℤ) := by rw [hxc]; exact hxL
  have hyrInt : (y : ℤ) < (L : ℤ) := by rw [hyc]; exact hyL
  have hxr : x < L := by exact_mod_cast hxrInt
  have hyr : y < L := by exact_mod_cast hyrInt
  apply Finset.mem_image.mpr
  refine ⟨(x, y), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hxr, Finset.mem_range.mpr hyr⟩, ?_⟩
  have hvp : v.1.1 = p := (congrArg Prod.fst hpv).symm
  rw [hvp, hxc, hyc]

/-- Every quotient site in the torus rectangle comes from a plane-rectangle site. -/
theorem squareTorusRectSiteMap_surjective (n L : ℕ) :
    Function.Surjective (squareTorusRectSiteMap n L) := by
  classical
  intro q
  have hqmem : q.1 ∈
      ((Finset.range L).product (Finset.range L)).image
        (fun p : ℕ × ℕ => QuotientAddGroup.mk ((p.1 : ℤ), (p.2 : ℤ))) := by
    rw [← squareTorusRectBlock_eq_natImage]
    exact q.2
  rcases Finset.mem_image.mp hqmem with ⟨⟨x, y⟩, hp, hq⟩
  have hx : x < L := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  have hy : y < L := Finset.mem_range.mp (Finset.mem_product.mp hp).2
  let v : HexVertex := blackVertex ((x : ℤ), (y : ℤ))
  have hv : v ∈ entropyRectangle L L := by
    rw [entropyRectangle_eq_natImage]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, rfl⟩
  refine ⟨⟨v, hv⟩, ?_⟩
  apply Subtype.ext
  change QuotientAddGroup.mk ((x : ℤ), (y : ℤ)) = q.1
  exact hq

/-- Pull a torus rectangle record back to the plane rectangle by the quotient coordinate map. -/
@[expose] def squareTorusRectPlaneRecord (n L : ℕ)
    (M : SquareTorusOrientationMatching n) :
    entropyRectangle L L → Fin 3 :=
  fun v => M.val (QuotientAddGroup.mk v.1.1, true)

/-- The plane lift's finite rectangle law is the pushforward of the torus matching law through
the quotient-coordinate record map. -/
theorem squareTorusRectPlaneRecord_law (n L : ℕ) (w : LiquidHoneycombWeights) :
    finiteRecordLaw (freeSquareTorusMeasure n w) (matchingRecord (entropyRectangle L L)) =
      entropyPush (squareTorusMatchingRealMass n w) (squareTorusRectPlaneRecord n L) := by
  classical
  let S := entropyRectangle L L
  let F := squareTorusPlaneLift n
  let event (η : S → Fin 3) :=
    {T : PlaneHoneycombMatching | ∀ v : S, T.val v.1 = η v}
  have hF : Measurable F := measurable_of_finite F
  have hset (η : S → Fin 3) : MeasurableSet (event η) := by
    dsimp [event]
    rw [show {T : PlaneHoneycombMatching | ∀ v : S, T.val v.1 = η v} =
      ⋂ v : S, {T : PlaneHoneycombMatching | T.val v.1 = η v} by
        ext T
        simp]
    exact MeasurableSet.iInter fun v =>
      (measurableSet_singleton (η v)).preimage
        ((measurable_pi_apply v.1).comp measurable_subtype_coe)
  have hevent (η : S → Fin 3) :
      (matchingRecord S) ⁻¹' {η} = event η := by
    ext T
    simp [event, matchingRecord, funext_iff]
  have hblackSite (v : S) : v.1 = blackVertex v.1.1 := by
    rcases Finset.mem_image.mp v.2 with ⟨p, hp, hpv⟩
    have hcoord : p = v.1.1 := congrArg Prod.fst hpv
    calc
      v.1 = blackVertex p := hpv.symm
      _ = blackVertex v.1.1 := congrArg blackVertex hcoord
  have hvalue (M : SquareTorusOrientationMatching n) (v : S) :
      (F M).val v.1 = M.val (QuotientAddGroup.mk v.1.1, true) := by
    have hb := squareTorusPlaneLift_black n M v.1.1
    change (F M).val (blackVertex v.1.1) = _ at hb
    rw [← hblackSite v] at hb
    exact hb
  have hrecord (M : SquareTorusOrientationMatching n) (η : S → Fin 3) :
      F M ∈ event η ↔ squareTorusRectPlaneRecord n L M = η := by
    simp only [event, Set.mem_setOf_eq, funext_iff, squareTorusRectPlaneRecord]
    constructor
    · intro h v
      rw [← hvalue M v]
      exact h v
    · intro h v
      rw [hvalue M v]
      exact h v
  funext η
  unfold finiteRecordLaw
  rw [hevent η, freeSquareTorusMeasure_eq_planeLift]
  change (((freeSquareTorusPMF n w).map (squareTorusPlaneLift n)).toMeasure
    (event η)).toReal = _
  rw [PMF.toMeasure_map_apply (squareTorusPlaneLift n)
    (freeSquareTorusPMF n w) _ hF (hset η)]
  rw [(freeSquareTorusPMF n w).toMeasure_apply (measurableSet_preimage hF (hset η))]
  rw [tsum_fintype]
  rw [ENNReal.toReal_sum]
  · unfold entropyPush
    simp only [squareTorusMatchingRealMass]
    apply Finset.sum_congr rfl
    intro M hM
    by_cases h : squareTorusRectPlaneRecord n L M = η
    · have hm : F M ∈ event η := (hrecord M η).2 h
      simp [h, Set.indicator_apply, hm]
    · have hm : F M ∉ event η := fun hm => h ((hrecord M η).1 hm)
      simp [h, Set.indicator_apply, hm]
  · intro M hM
    by_cases hm : F M ∈ event η
    · simpa [Set.indicator_apply, hm] using (freeSquareTorusPMF n w).apply_ne_top M
    · simp [Set.indicator_apply, hm]

/-- The finite-torus rectangle record entropy is exactly the entropy of the plane-lift law's
matching rectangle. The map from plane sites onto quotient sites is surjective, so its pullback
is injective on the finite record alphabet even when the torus is smaller than the rectangle. -/
theorem squareTorusRecordEntropy_eq_matchingRectangleEntropy (n L : ℕ)
    (w : LiquidHoneycombWeights) :
    squareTorusRecordEntropy n w (squareTorusRectBlock n L) =
      matchingRectangleEntropy (freeSquareTorusMeasure n w) L L := by
  classical
  let B := squareTorusRectBlock n L
  let S := entropyRectangle L L
  let pull : (B → Fin 3) → (S → Fin 3) := fun η v => η (squareTorusRectSiteMap n L v)
  have hpull : Function.Injective pull := by
    intro η ζ h
    funext q
    obtain ⟨v, hv⟩ := squareTorusRectSiteMap_surjective n L q
    have hval := congrFun h v
    change η (squareTorusRectSiteMap n L v) =
      ζ (squareTorusRectSiteMap n L v) at hval
    rw [hv] at hval
    exact hval
  have hrec : squareTorusRectPlaneRecord n L =
      pull ∘ squareTorusBlackRecord B := by
    funext M v
    rfl
  unfold squareTorusRecordEntropy matchingRectangleEntropy matchingRecordEntropy recordEntropy
  rw [squareTorusRectPlaneRecord_law]
  rw [hrec]
  rw [← entropyPush_comp]
  exact (shannonEntropy_push_injective
    (entropyPush (squareTorusMatchingRealMass n w) (squareTorusBlackRecord B))
    pull hpull).symm

end TiltedIsing.Impl.Dimers

end
