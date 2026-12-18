-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3DlrLocal
public import TiltedIsing.Impl.Dimers.Input3DlrResample

import Mathlib.Tactic

/-!
# Route B, (iii), torus side: the finite DLR identity for the free torus law

Fix a finite set `S` of triangles and a side `n+3` such that the quotient map
`quotientHex (squareHoneycombPeriod n)` is injective on the second neighbourhood of `S`.  A torus
matching `M` is determined by its mask `torusMask n S M` (its orientations off the image of `S`)
and its restriction `torusRestr n S M` to `S` (`torusMask_torusRestr_injective`).  The Boltzmann
weight factors as an exterior factor times `input3LocalWeight` of the restriction
(`squareTorusMatchingWeight_factor`).  The interior assignments `ξ` that can be glued to the
exterior of `M` are exactly those for which the spliced plane lift of `M` is a matching
(`torus_glue_iff`).  The abstract identity `input3_resample_identity` then gives the finite
DLR identity `torus_dlr_identity`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology Classical
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The quotient map of the square torus is injective on every finite set once the side is large. -/
theorem exists_injOn_quotientHex (G : Finset HexVertex) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Set.InjOn (quotientHex (squareHoneycombPeriod n)) (G : Set HexVertex) := by
  refine ⟨2 * G.sup (fun v => v.1.1.natAbs + v.1.2.natAbs), fun n hn v hv v' hv' h => ?_⟩
  simp only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem] at h
  obtain ⟨h1, h2⟩ := h
  have hmem : squareTorusResidue n (v.1 - v'.1) = 0 := h1
  have hx : ((v.1.1 - v'.1.1 : ℤ) : ZMod (n + 3)) = 0 := by
    have := congrArg Prod.fst hmem
    simpa [squareTorusResidue] using this
  have hy : ((v.1.2 - v'.1.2 : ℤ) : ZMod (n + 3)) = 0 := by
    have := congrArg Prod.snd hmem
    simpa [squareTorusResidue] using this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  have hv1 : v.1.1.natAbs + v.1.2.natAbs ≤ G.sup (fun v => v.1.1.natAbs + v.1.2.natAbs) :=
    Finset.le_sup (f := fun v : HexVertex => v.1.1.natAbs + v.1.2.natAbs) hv
  have hv1' : v'.1.1.natAbs + v'.1.2.natAbs ≤ G.sup (fun v => v.1.1.natAbs + v.1.2.natAbs) :=
    Finset.le_sup (f := fun v : HexVertex => v.1.1.natAbs + v.1.2.natAbs) hv'
  have hx0 : v.1.1 - v'.1.1 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx
    omega
  have hy0 : v.1.2 - v'.1.2 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hy
    omega
  exact Prod.ext (Prod.ext (sub_eq_zero.1 hx0) (sub_eq_zero.1 hy0)) h2

section Glue

variable (n : ℕ) (S : Finset HexVertex)

/-- The orientations of a torus matching off the image of `S`, with `0` written on the image. -/
noncomputable def torusMask (M : SquareTorusOrientationMatching n) :
    QuotientHexVertex (squareHoneycombPeriod n) → Fin 3 :=
  fun q => if q ∈ S.image (quotientHex (squareHoneycombPeriod n)) then 0 else M.val q

/-- The orientations of a torus matching at the images of the triangles of `S`. -/
def torusRestr (M : SquareTorusOrientationMatching n) : S → Fin 3 :=
  fun v => M.val (quotientHex (squareHoneycombPeriod n) v.1)

variable {n S}

theorem torusMask_torusRestr_injective
    {M M' : SquareTorusOrientationMatching n}
    (hm : torusMask n S M = torusMask n S M') (hr : torusRestr n S M = torusRestr n S M') :
    M = M' := by
  apply Subtype.ext
  funext q
  by_cases hq : q ∈ S.image (quotientHex (squareHoneycombPeriod n))
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact congrFun hr ⟨v, hv⟩
  · have := congrFun hm q
    simpa only [torusMask, hq, ↓reduceIte] using this

/-- A torus matching with the same mask as `M` and restriction `ξ` makes the spliced plane lift
of `M` a matching near `S`. -/
theorem spliceMatching_of_torus_glue
    (hinj : Set.InjOn (quotientHex (squareHoneycombPeriod n))
      (input3Nbhd (input3Nbhd S) : Set HexVertex))
    {M M' : SquareTorusOrientationMatching n} {ξ : S → Fin 3}
    (hm : torusMask n S M' = torusMask n S M) (hr : torusRestr n S M' = ξ) :
    Input3SpliceMatching S ξ (squareTorusPlaneLift n M).val := by
  subst hr
  have hSK : S ⊆ input3Nbhd (input3Nbhd S) := (subset_input3Nbhd S).trans (subset_input3Nbhd _)
  have hclaim : ∀ u ∈ input3Nbhd (input3Nbhd S),
      input3Splice S (torusRestr n S M') (squareTorusPlaneLift n M).val u =
        (squareTorusPlaneLift n M').val u := by
    intro u hu
    rw [squareTorusPlaneLift_val]
    by_cases huS : u ∈ S
    · rw [input3Splice_of_mem _ _ huS]
      rfl
    · rw [input3Splice_of_not_mem _ _ huS, squareTorusPlaneLift_val]
      have hnot : quotientHex (squareHoneycombPeriod n) u ∉
          S.image (quotientHex (squareHoneycombPeriod n)) := by
        intro hmem
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.1 hmem
        exact huS (hinj (hSK hv) hu hvu ▸ hv)
      have := congrFun hm (quotientHex (squareHoneycombPeriod n) u)
      simp only [torusMask, hnot, ↓reduceIte] at this
      exact this.symm
  intro v hv
  rw [hclaim v (subset_input3Nbhd _ hv),
    hclaim _ (lozengeNeighbor_mem_input3Nbhd hv _)]
  exact (squareTorusPlaneLift n M').property.2 v

/-- If the spliced plane lift of `M` is a matching near `S`, there is a torus matching with the
same mask and restriction `ξ`. -/
theorem exists_torus_glue
    (hinj : Set.InjOn (quotientHex (squareHoneycombPeriod n))
      (input3Nbhd (input3Nbhd S) : Set HexVertex))
    (M : SquareTorusOrientationMatching n) (ξ : S → Fin 3)
    (h : Input3SpliceMatching S ξ (squareTorusPlaneLift n M).val) :
    ∃ M' : SquareTorusOrientationMatching n,
      torusMask n S M' = torusMask n S M ∧ torusRestr n S M' = ξ := by
  have hSK : S ⊆ input3Nbhd (input3Nbhd S) := (subset_input3Nbhd S).trans (subset_input3Nbhd _)
  let m' : QuotientHexVertex (squareHoneycombPeriod n) → Fin 3 := fun q =>
    if hq : ∃ v ∈ S, quotientHex (squareHoneycombPeriod n) v = q then
      ξ ⟨hq.choose, hq.choose_spec.1⟩ else M.val q
  have hm'S : ∀ v (hv : v ∈ S), m' (quotientHex (squareHoneycombPeriod n) v) = ξ ⟨v, hv⟩ := by
    intro v hv
    have hq : ∃ u ∈ S, quotientHex (squareHoneycombPeriod n) u =
        quotientHex (squareHoneycombPeriod n) v := ⟨v, hv, rfl⟩
    have hc : hq.choose = v := hinj (hSK hq.choose_spec.1) (hSK hv) hq.choose_spec.2
    simp only [m', hq, ↓reduceDIte]
    exact congrArg ξ (Subtype.ext hc)
  have hm'out : ∀ q, (¬ ∃ v ∈ S, quotientHex (squareHoneycombPeriod n) v = q) →
      m' q = M.val q := fun q hq => by simp only [m', hq, ↓reduceDIte]
  have hKP : ∀ u ∈ input3Nbhd (input3Nbhd S),
      m' (quotientHex (squareHoneycombPeriod n) u) =
        input3Splice S ξ (squareTorusPlaneLift n M).val u := by
    intro u hu
    by_cases huS : u ∈ S
    · rw [hm'S u huS, input3Splice_of_mem _ _ huS]
    · have hq : ¬ ∃ v ∈ S, quotientHex (squareHoneycombPeriod n) v =
          quotientHex (squareHoneycombPeriod n) u := by
        rintro ⟨v, hv, hvu⟩
        exact huS (hinj (hSK hv) hu hvu ▸ hv)
      rw [hm'out _ hq, input3Splice_of_not_mem _ _ huS, squareTorusPlaneLift_val]
  have hmatch : ∀ q, m' (quotientNeighbor (squareHoneycombPeriod n) q (m' q)) = m' q := by
    intro q
    by_cases hA : ∃ v ∈ input3Nbhd S, quotientHex (squareHoneycombPeriod n) v = q
    · obtain ⟨v, hv, rfl⟩ := hA
      rw [hKP v (subset_input3Nbhd _ hv), quotientNeighbor_mk,
        hKP _ (lozengeNeighbor_mem_input3Nbhd hv _)]
      exact h v hv
    · have hqS : ¬ ∃ v ∈ S, quotientHex (squareHoneycombPeriod n) v = q :=
        fun ⟨v, hv, hvq⟩ => hA ⟨v, subset_input3Nbhd S hv, hvq⟩
      rw [hm'out q hqS]
      have hq' : ¬ ∃ v ∈ S, quotientHex (squareHoneycombPeriod n) v =
          quotientNeighbor (squareHoneycombPeriod n) q (M.val q) := by
        rintro ⟨v, hv, hvq⟩
        apply hA
        refine ⟨lozengeNeighbor v (M.val q), lozengeNeighbor_mem_input3Nbhd hv _, ?_⟩
        rw [← quotientNeighbor_mk, hvq]
        exact quotientNeighbor_involutive (squareHoneycombPeriod n) (M.val q) q
      rw [hm'out _ hq']
      exact M.property q
  refine ⟨⟨m', hmatch⟩, ?_, ?_⟩
  · funext q
    simp only [torusMask]
    by_cases hq : q ∈ S.image (quotientHex (squareHoneycombPeriod n))
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      exact hm'out q (fun ⟨v, hv, hvq⟩ => hq (Finset.mem_image.2 ⟨v, hv, hvq⟩))
  · funext v
    exact hm'S v.1 v.2

/-- The interior assignments that can be glued to the exterior of `M` are exactly those whose
splice with the plane lift of `M` is a matching. -/
theorem torus_glue_iff
    (hinj : Set.InjOn (quotientHex (squareHoneycombPeriod n))
      (input3Nbhd (input3Nbhd S) : Set HexVertex))
    (M : SquareTorusOrientationMatching n) (ξ : S → Fin 3) :
    (∃ M' : SquareTorusOrientationMatching n,
      torusMask n S M' = torusMask n S M ∧ torusRestr n S M' = ξ) ↔
      Input3SpliceMatching S ξ (squareTorusPlaneLift n M).val :=
  ⟨fun ⟨_, hm, hr⟩ => spliceMatching_of_torus_glue hinj hm hr, exists_torus_glue hinj M ξ⟩

end Glue

section Weight

variable (n : ℕ) (S : Finset HexVertex) (w : LiquidHoneycombWeights)

/-- The Boltzmann weight of the black triangles outside the image of `S`. -/
noncomputable def torusExteriorWeight
    (y : QuotientHexVertex (squareHoneycombPeriod n) → Fin 3) : ℝ :=
  ∏ q : HexCoord ⧸ squareHoneycombPeriod n,
    if (q, true) ∈ S.image (quotientHex (squareHoneycombPeriod n)) then 1
    else planeOrientationWeight w (y (q, true))

variable {n S w}

/-- The weight of a torus matching is the exterior weight of its mask times the local weight of
its restriction to `S`. -/
theorem squareTorusMatchingWeight_factor
    (hS : Set.InjOn (quotientHex (squareHoneycombPeriod n)) (S : Set HexVertex))
    (M : SquareTorusOrientationMatching n) :
    squareTorusMatchingWeight w M =
      torusExteriorWeight n S w (torusMask n S M) * input3LocalWeight w S (torusRestr n S M) := by
  unfold squareTorusMatchingWeight torusExteriorWeight
  have h1 : ∀ q : HexCoord ⧸ squareHoneycombPeriod n,
      planeOrientationWeight w (M.val (q, true)) =
        (if (q, true) ∈ S.image (quotientHex (squareHoneycombPeriod n)) then 1
          else planeOrientationWeight w (torusMask n S M (q, true))) *
        (if (q, true) ∈ S.image (quotientHex (squareHoneycombPeriod n)) then
          planeOrientationWeight w (M.val (q, true)) else 1) := by
    intro q
    by_cases hq : (q, true) ∈ S.image (quotientHex (squareHoneycombPeriod n))
    · simp [hq]
    · simp [hq, torusMask]
  rw [Finset.prod_congr rfl (fun q _ => h1 q), Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  have himg : Finset.univ.filter (fun q : HexCoord ⧸ squareHoneycombPeriod n =>
      (q, true) ∈ S.image (quotientHex (squareHoneycombPeriod n))) =
      (S.filter (fun v => v.2 = true)).image
        (fun v => (QuotientAddGroup.mk v.1 : HexCoord ⧸ squareHoneycombPeriod n)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, quotientHex,
      Prod.mk.injEq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      exact ⟨v, ⟨hv, h2⟩, h1⟩
    · rintro ⟨v, ⟨hv, h2⟩, h1⟩
      exact ⟨v, hv, h1, h2⟩
  rw [himg, Finset.prod_image]
  · unfold input3LocalWeight torusRestr
    rw [show (∏ v : S, if v.1.2 then planeOrientationWeight w
        (M.val (quotientHex (squareHoneycombPeriod n) v.1)) else 1) =
      ∏ v ∈ S, (if v.2 then planeOrientationWeight w
        (M.val (quotientHex (squareHoneycombPeriod n) v)) else 1) from
      Finset.prod_coe_sort S (fun v => if v.2 then planeOrientationWeight w
        (M.val (quotientHex (squareHoneycombPeriod n) v)) else 1)]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv2 : v.2 = true := (Finset.mem_filter.1 hv).2
    simp [quotientHex, hv2]
  · intro v hv v' hv' h
    have hv2 : v.2 = true := (Finset.mem_filter.1 hv).2
    have hv2' : v'.2 = true := (Finset.mem_filter.1 hv').2
    apply hS (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv').1
    simp only [quotientHex, Prod.mk.injEq]
    exact ⟨h, hv2.trans hv2'.symm⟩

end Weight

section Identity

/-- The event that the orientations at the triangles of `s` lie in the prescribed sets. -/
def input3Event (S : Finset HexVertex) (s : Finset {v // v ∉ S})
    (t : {v // v ∉ S} → Set (Fin 3)) : Set PlaneHoneycombMatching :=
  {N | ∀ i ∈ s, N.val i.1 ∈ t i}

/-- The finite orientation cylinder over `S` fixed by `ξ`. -/
def input3Cyl (S : Finset HexVertex) (ξ : S → Fin 3) : Set PlaneHoneycombMatching :=
  {N | ∀ v : S, N.val v.1 = ξ v}

/-- **Finite DLR identity for the free torus law.**  If the quotient map is injective on the second
neighbourhood of `S` and on the triangles of `s`, then the free torus law satisfies the resampling
identity for the event `input3Event S s t`. -/
theorem torus_dlr_identity (n : ℕ) (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ : S → Fin 3) (s : Finset {v // v ∉ S}) (t : {v // v ∉ S} → Set (Fin 3))
    (hinj : Set.InjOn (quotientHex (squareHoneycombPeriod n))
      ((input3Nbhd (input3Nbhd S) ∪ s.image Subtype.val : Finset HexVertex) : Set HexVertex)) :
    ∑ M : SquareTorusOrientationMatching n, ((freeSquareTorusPMF n w) M).toReal *
        (input3Event S s t ∩ input3Cyl S ξ).indicator (fun _ => (1 : ℝ))
          (squareTorusPlaneLift n M) =
      ∑ M : SquareTorusOrientationMatching n, ((freeSquareTorusPMF n w) M).toReal *
        (input3Event S s t).indicator (fun N => input3Density w S ξ N.val)
          (squareTorusPlaneLift n M) := by
  have hK : Set.InjOn (quotientHex (squareHoneycombPeriod n))
      (input3Nbhd (input3Nbhd S) : Set HexVertex) :=
    hinj.mono (by simp)
  have hSK : S ⊆ input3Nbhd (input3Nbhd S) := (subset_input3Nbhd S).trans (subset_input3Nbhd _)
  have hSinj : Set.InjOn (quotientHex (squareHoneycombPeriod n)) (S : Set HexVertex) :=
    hK.mono (by exact_mod_cast hSK)
  let B : Set (QuotientHexVertex (squareHoneycombPeriod n) → Fin 3) :=
    {y | ∀ i ∈ s, y (quotientHex (squareHoneycombPeriod n) i.1) ∈ t i}
  have hev : ∀ M : SquareTorusOrientationMatching n,
      squareTorusPlaneLift n M ∈ input3Event S s t ↔ torusMask n S M ∈ B := by
    intro M
    refine forall₂_congr fun i hi => ?_
    have hnot : quotientHex (squareHoneycombPeriod n) i.1 ∉
        S.image (quotientHex (squareHoneycombPeriod n)) := by
      intro hmem
      obtain ⟨v, hv, hvi⟩ := Finset.mem_image.1 hmem
      have := hinj (Finset.mem_coe.2 (Finset.mem_union_left _ (hSK hv)))
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, rfl⟩))) hvi
      exact i.2 (this ▸ hv)
    rw [squareTorusPlaneLift_val]
    simp only [torusMask, hnot, ↓reduceIte]
  have hcyl : ∀ M : SquareTorusOrientationMatching n,
      squareTorusPlaneLift n M ∈ input3Cyl S ξ ↔ torusRestr n S M = ξ := by
    intro M
    rw [funext_iff]
    refine forall_congr' fun v => ?_
    rw [squareTorusPlaneLift_val]
    rfl
  have hadm : ∀ (M : SquareTorusOrientationMatching n) (ξ' : S → Fin 3),
      (∃ M', torusMask n S M' = torusMask n S M ∧ torusRestr n S M' = ξ') ↔
        Input3SpliceMatching S ξ' (squareTorusPlaneLift n M).val := fun M ξ' =>
    torus_glue_iff hK M ξ'
  have hdens : ∀ M : SquareTorusOrientationMatching n,
      input3Density w S ξ (squareTorusPlaneLift n M).val =
        if (∃ M', torusMask n S M' = torusMask n S M ∧ torusRestr n S M' = ξ) then
          input3LocalWeight w S ξ / (∑ ξ', if (∃ M', torusMask n S M' = torusMask n S M ∧
            torusRestr n S M' = ξ') then input3LocalWeight w S ξ' else 0) else 0 := by
    intro M
    unfold input3Density input3Partition
    simp only [hadm]
  have hZ : 0 < squareTorusPartitionFunction n w := squareTorusPartitionFunction_pos n w
  have key := input3_resample_identity (torusMask n S) (torusRestr n S)
    (fun M M' h1 h2 => torusMask_torusRestr_injective h1 h2) (torusExteriorWeight n S w)
    (input3LocalWeight w S) (input3LocalWeight_pos w S) B ξ
  have hL : ∀ M : SquareTorusOrientationMatching n,
      ((freeSquareTorusPMF n w) M).toReal *
        (input3Event S s t ∩ input3Cyl S ξ).indicator (fun _ => (1 : ℝ))
          (squareTorusPlaneLift n M) =
      (squareTorusPartitionFunction n w)⁻¹ *
        (torusExteriorWeight n S w (torusMask n S M) * input3LocalWeight w S (torusRestr n S M) *
          (if torusMask n S M ∈ B ∧ torusRestr n S M = ξ then 1 else 0)) := by
    intro M
    rw [freeSquareTorusPMF_toReal_eq_weight_div, squareTorusMatchingWeight_factor hSinj,
      Set.indicator_apply]
    simp only [Set.mem_inter_iff, hev, hcyl]
    split_ifs <;> ring
  have hR : ∀ M : SquareTorusOrientationMatching n,
      ((freeSquareTorusPMF n w) M).toReal *
        (input3Event S s t).indicator (fun N => input3Density w S ξ N.val)
          (squareTorusPlaneLift n M) =
      (squareTorusPartitionFunction n w)⁻¹ *
        (torusExteriorWeight n S w (torusMask n S M) * input3LocalWeight w S (torusRestr n S M) *
          (if torusMask n S M ∈ B then
            (if (∃ M', torusMask n S M' = torusMask n S M ∧ torusRestr n S M' = ξ) then
              input3LocalWeight w S ξ / (∑ ξ', if (∃ M', torusMask n S M' = torusMask n S M ∧
                torusRestr n S M' = ξ') then input3LocalWeight w S ξ' else 0) else 0)
          else 0)) := by
    intro M
    rw [freeSquareTorusPMF_toReal_eq_weight_div, squareTorusMatchingWeight_factor hSinj,
      Set.indicator_apply]
    simp only [hev, hdens]
    split_ifs <;> ring
  simp only [hL, hR, ← Finset.mul_sum]
  congr 1
  convert key

end Identity

end TiltedIsing.Impl.Dimers

end
