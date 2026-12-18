-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryProjection
public import TiltedIsing.Impl.Transfer.SosPhysicalSortingCharge
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistorySortingCharge
import TiltedIsing.Impl.Sos.ColumnCarrierPlanarComponent
import TiltedIsing.Impl.Sos.SmallLocalityFibers
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Complete SOS lists give signed sorting-line certificates -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def sortingStages (j : Fin 2) (p : SosPhysicalTriple) : (Cube → Bool) × (Cube → Bool) :=
  (occupiedCubeConfiguration (p (if j = 0 then 1 else 0)),
    occupiedCubeConfiguration (p (if j = 0 then 2 else 1)))

private def planarSortingStages {φ : PlanarFootprintReference}
    (j : Fin 2) (h : SosFinitePlanarHistory φ) : (Cube → Bool) × (Cube → Bool) :=
  if j = 0 then (h.intermediate.val,φ.spin) else (h.finalState.val,h.intermediate.val)

private def changes (s : (Cube → Bool) × (Cube → Bool)) (c : Cube) : Prop :=
  s.1 c ≠ s.2 c

private def signed (s : (Cube → Bool) × (Cube → Bool)) (c : Cube) : ℤ :=
  sosSortingSpinCount (s.1 c) - sosSortingSpinCount (s.2 c)

private theorem signed_eq_zero_of_noChange {s : (Cube → Bool) × (Cube → Bool)} {c : Cube}
    (h : ¬ changes s c) : signed s c = 0 := by
  unfold changes at h
  simp [signed, not_not.mp h]

private theorem change_tile {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (d : SosCommonLiftComponent φ β) (j : Fin 2) (c : Cube)
    (hc : changes (planarSortingStages j d.2.val) c) :
    SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (squareOfCube c)) ∈ d.1 := by
  let h := d.2.val
  obtain ⟨D,hD⟩ : ∃ D : h.Defect, h.changesColumn (squareOfCube c) D := by
    fin_cases j
    · change h.intermediate.val c ≠ φ.spin c at hc
      have he : ∃ a ∈ h.outerDefects, axisPlanePoint 0 c ∈ axisDefectSupport 0 a.val.val φ.spin := by
        by_contra hn
        push_neg at hn
        exact hc (h.outerPatch.2 c hn)
      obtain ⟨a,ha,hs⟩ := he
      exact ⟨.inl ⟨a,ha⟩, ⟨c.2.2, fun he => hc ((h.outerPatch.1 a ha c hs).trans he)⟩⟩
    · change h.finalState.val c ≠ h.intermediate.val c at hc
      have he : ∃ a ∈ h.innerDefects, axisPlanePoint 1 c ∈
          axisDefectSupport 1 a.val.val h.intermediate.val := by
        by_contra hn
        push_neg at hn
        exact hc (h.innerPatch.2 c hn)
      obtain ⟨a,ha,hs⟩ := he
      exact ⟨.inr ⟨a,ha⟩, ⟨c.2.2, fun he => hc ((h.innerPatch.1 a ha c hs).trans he)⟩⟩
  have hface := h.changesColumn_face (squareOfCube c) D hD
  exact (h.assignedFootprint_subset_of_summandIncluded β hR d.1 d.2.property D hface).2

private theorem change_disjoint {φ : PlanarFootprintReference} {β : ℝ}
    (hR : 2 ≤ historyRadius β) (d e : SosCommonLiftComponent φ β)
    (hdis : Disjoint d.1 e.1) (j : Fin 2) (c x : Cube)
    (hcx : axisPlanePoint (j.castAdd 1) c = axisPlanePoint (j.castAdd 1) x)
    (hd : changes (planarSortingStages j d.2.val) c)
    (he : changes (planarSortingStages j e.2.val) x) : False := by
  fin_cases j
  · exact sosPlanarOuterSortingLine_disjoint hR d.1 e.1 d.2 e.2 hdis c x hcx hd he
  · exact sosPlanarInnerSortingLine_disjoint hR d.1 e.1 d.2 e.2 hdis c x hcx hd he

private theorem spinPair_of_flags {a b c b' c' : Bool}
    (h : (decide (b ≠ a), decide (c ≠ b)) =
      (decide (b' ≠ a), decide (c' ≠ b'))) : b = b' ∧ c = c' := by
  cases a <;> cases b <;> cases c <;> cases b' <;> cases c' <;> simp_all

private theorem graphStages_at_column {φ : PlanarFootprintReference} {β : ℝ}
    (lists : Square → Finset (SosCommonLiftComponent φ β)) (p : SosPhysicalTriple)
    (hread : sosMarkedReadoutOfCompleteLists φ lists = sosMarkedColumnReadoutOfTriple p)
    (j : Fin 2) (c : Cube) :
    let s := sortingStages j p
    let z := squareOfCube c
    match sosCompleteHistoryAtColumn z (lists z) with
    | none => s.1 c = φ.spin c ∧ s.2 c = φ.spin c
    | some h => s.1 c = (planarSortingStages j h).1 c ∧ s.2 c = (planarSortingStages j h).2 c := by
  dsimp only
  let z := squareOfCube c
  have hφ : occupiedCubeConfiguration (p 2) c = φ.spin c := by
    have hh : TiltedIsing.columnHeight φ.spin = p 2 := congrArg Prod.fst hread
    have hg := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2)
      (planarHistory_reference_orders φ).2.2 z c.2.2
    change φ.spin (z.1,z.2,c.2.2) = decide (c.2.2 < TiltedIsing.columnHeight φ.spin z) at hg
    change decide (c.2.2 < p 2 z) = _
    rw [← hh, ← hg]
    rfl
  have hflags := congrArg (fun r : SosMarkedColumnReadout => r.2 c) hread
  change (match sosCompleteHistoryAtColumn z (lists z) with
    | none => (false, false)
    | some h => (decide (h.intermediate.val c ≠ φ.spin c),
        decide (h.finalState.val c ≠ h.intermediate.val c))) =
    (decide (occupiedCubeConfiguration (p 1) c ≠ occupiedCubeConfiguration (p 2) c),
      decide (occupiedCubeConfiguration (p 0) c ≠ occupiedCubeConfiguration (p 1) c)) at hflags
  rw [hφ] at hflags
  cases hz : sosCompleteHistoryAtColumn z (lists z) with
  | none =>
    rw [hz] at hflags
    have hs := spinPair_of_flags (a := φ.spin c)
      (b' := φ.spin c) (c' := φ.spin c) (by simpa using hflags.symm)
    fin_cases j
    · exact ⟨hs.1,hφ⟩
    · exact ⟨hs.2,hs.1⟩
  | some h =>
    rw [hz] at hflags
    have hs := spinPair_of_flags hflags.symm
    fin_cases j
    · exact ⟨hs.1,hφ⟩
    · exact ⟨hs.2,hs.1⟩

private def witnessStages {φ : PlanarFootprintReference} (j : Fin 2)
    (h : Option (SosFinitePlanarHistory φ)) : (Cube → Bool) × (Cube → Bool) :=
  match h with
  | none => (φ.spin,φ.spin)
  | some h => planarSortingStages j h

private theorem sortingLine_signedWitness
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (lists : Square → Finset (SosCommonLiftComponent φ β)) (p : SosPhysicalTriple)
    (hread : sosMarkedReadoutOfCompleteLists φ lists = sosMarkedColumnReadoutOfTriple p)
    (hdis : ∀ z w, ∀ d ∈ lists z, ∀ e ∈ lists w, d ≠ e → Disjoint d.1 e.1)
    (hcover : ∀ z w, ∀ d ∈ lists z,
      SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin w) ∈ d.1 → d ∈ lists w)
    (j : Fin 2) (i : Fin 3)
    (hunique : ∀ d e : SosCommonLiftComponent φ β, Disjoint d.1 e.1 →
      ∀ x y : Cube, axisPlanePoint i x = axisPlanePoint i y →
        changes (planarSortingStages j d.2.val) x → changes (planarSortingStages j e.2.val) y → False)
    (c : Cube) :
    ∃ h : Option (SosFinitePlanarHistory φ), ∀ k : ℤ,
      signed (sortingStages j p) (setCubeCoord c i k) =
        signed (witnessStages j h) (setCubeCoord c i k) := by
  let s := sortingStages j p
  let stage (d : SosCommonLiftComponent φ β) := planarSortingStages j d.2.val
  have hm (x : Cube) : changes s x →
      ∃ d ∈ lists (squareOfCube x), changes (stage d) x ∧ signed s x = signed (stage d) x := by
    intro hx
    have hs := graphStages_at_column lists p hread j x
    cases hsel : sosCompleteHistoryAtColumn (squareOfCube x) (lists (squareOfCube x)) with
    | none =>
      dsimp only at hs
      rw [hsel] at hs
      exact (hx (hs.1.trans hs.2.symm)).elim
    | some h =>
      have he : ∃ d ∈ lists (squareOfCube x),
          SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (squareOfCube x)) ∈ d.1 := by
        by_contra hn
        have hz : sosCompleteHistoryAtColumn (squareOfCube x) (lists (squareOfCube x)) = none :=
          dite_eq_right hn
        rw [hz] at hsel
        cases hsel
      obtain ⟨d, hd, ht⟩ := he
      have hh := sosCompleteHistoryAtColumn_eq_some (squareOfCube x) _ (hdis _ _) hd ht
      dsimp only at hs
      rw [hh] at hs
      exact ⟨d,hd,fun hn => hx (hs.1.trans (hn.trans hs.2.symm)), by
        change sosSortingSpinCount (s.1 x) - sosSortingSpinCount (s.2 x) = _
        rw [hs.1,hs.2]
        rfl⟩
  have hmatch (z : Square) (d : SosCommonLiftComponent φ β) (hd : d ∈ lists z)
      (x : Cube) (hx : changes (stage d) x) : signed s x = signed (stage d) x := by
    have ht := change_tile hR d j x hx
    have hdx := hcover z (squareOfCube x) d hd ht
    have he := sosCompleteHistoryAtColumn_eq_some (squareOfCube x) _ (hdis _ _) hdx ht
    have hs := graphStages_at_column lists p hread j x
    dsimp only at hs
    rw [he] at hs
    change sosSortingSpinCount (s.1 x) - sosSortingSpinCount (s.2 x) = _
    rw [hs.1,hs.2]
    rfl
  by_cases he : ∃ z, ∃ d ∈ lists z, ∃ x, axisPlanePoint i x = axisPlanePoint i c ∧ changes (stage d) x
  · obtain ⟨z, d, hd, x, hx, hdx⟩ := he
    refine ⟨some d.2.val, ?_⟩
    intro k
    let y := setCubeCoord c i k
    change signed s y = signed (stage d) y
    by_cases hy : changes (stage d) y
    · exact hmatch z d hd y hy
    · rw [signed_eq_zero_of_noChange hy]
      apply signed_eq_zero_of_noChange
      intro hsy
      obtain ⟨e, hdy, hey, _⟩ := hm y hsy
      have hne : d ≠ e := fun h => hy (h ▸ hey)
      exact hunique d e (hdis z _ d hd e hdy hne) x y
        (hx.trans (axisPlanePoint_setCubeCoord i c k).symm) hdx hey
  · refine ⟨none, ?_⟩
    intro k
    let y := setCubeCoord c i k
    change signed s y = sosSortingSpinCount (φ.spin y) - sosSortingSpinCount (φ.spin y)
    rw [sub_self]
    apply signed_eq_zero_of_noChange
    intro hy
    obtain ⟨d, hd, hdy, _⟩ := hm y hy
    exact he ⟨squareOfCube y,d,hd,y,axisPlanePoint_setCubeCoord i c k,hdy⟩

private theorem sortingSpinCount_injective : Function.Injective sosSortingSpinCount := by
  intro a b h
  cases a <;> cases b <;> simp_all [sosSortingSpinCount]

private theorem sortingEnds_of_signedWitness
    (f g a b : ℤ → Bool) (hg : HasEnds g) (ha : HasEnds a) (hb : HasEnds b)
    (h : ∀ k, sosSortingSpinCount (f k) - sosSortingSpinCount (g k) =
      sosSortingSpinCount (a k) - sosSortingSpinCount (b k)) :
    HasEnds f := by
  obtain ⟨⟨G,hG⟩,⟨G',hG'⟩⟩ := hg
  obtain ⟨⟨A,hA⟩,⟨A',hA'⟩⟩ := ha
  obtain ⟨⟨B,hB⟩,⟨B',hB'⟩⟩ := hb
  refine ⟨⟨min G (min A B), ?_⟩,⟨max G' (max A' B'), ?_⟩⟩
  · intro k hk
    have hkG := hk.trans_le (min_le_left G _)
    have hkA := hk.trans_le ((min_le_right G _).trans (min_le_left A _))
    have hkB := hk.trans_le ((min_le_right G _).trans (min_le_right A _))
    have he := h k
    rw [hG _ hkG, hA _ hkA, hB _ hkB, sub_self, sub_eq_zero] at he
    exact sortingSpinCount_injective he
  · intro k hk
    have hkG := (le_max_left G' _).trans hk
    have hkA := ((le_max_left A' _).trans (le_max_right G' _)).trans hk
    have hkB := ((le_max_right A' _).trans (le_max_right G' _)).trans hk
    have he := h k
    rw [hG' _ hkG, hA' _ hkA, hB' _ hkB, sub_self, sub_eq_zero] at he
    exact sortingSpinCount_injective he

/-- Complete disjoint column lists give both sorting certificates.
Each outer sorting line follows one history or the reference. For the
inner line the signed changes have one finite witness, while the
intermediate already has its proper ends and antitonicity. -/
theorem sosPhysicalSignedSortingCertificates_of_completeLists
    {φ : PlanarFootprintReference} {β : ℝ} (hR : 2 ≤ historyRadius β)
    (lists : Square → Finset (SosCommonLiftComponent φ β)) (p : SosPhysicalTriple)
    (hread : sosMarkedReadoutOfCompleteLists φ lists = sosMarkedColumnReadoutOfTriple p)
    (hdis : ∀ z w, ∀ d ∈ lists z, ∀ e ∈ lists w, d ≠ e → Disjoint d.1 e.1)
    (hcover : ∀ z w, ∀ d ∈ lists z,
      SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin w) ∈ d.1 → d ∈ lists w) :
    SosPhysicalSignedSortingCertificates p := by
  let mid := occupiedCubeConfiguration (p 1)
  let fin := occupiedCubeConfiguration (p 0)
  let ref := occupiedCubeConfiguration (p 2)
  have hφ : ref = φ.spin := by
    have hh : TiltedIsing.columnHeight φ.spin = p 2 := congrArg Prod.fst hread
    have hgraph := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2) (planarHistory_reference_orders φ).2.2
    funext c
    rcases c with ⟨x,y,k⟩
    exact (congrArg (fun a : ℤ => decide (k < a)) (congrFun hh (x,y)).symm).trans
      (hgraph (x,y) k).symm
  let w := sortingLine_signedWitness hR lists p hread hdis hcover
  have hline (i : Fin 3) (hi : i = 0 ∨ i = 1) (c : Cube) :
      ∃ τ : Cube → Bool, fiber i mid c = fiber i τ c ∧ HasFiberEnds i τ ∧ AntitoneIn 1 τ := by
    have hn (d e : SosCommonLiftComponent φ β) (hd : Disjoint d.1 e.1) (x y : Cube)
        (hxy : axisPlanePoint i x = axisPlanePoint i y)
        (hx : changes (planarSortingStages 0 d.2.val) x)
        (hy : changes (planarSortingStages 0 e.2.val) y) : False := by
      rcases hi with rfl | rfl
      · exact sosPlanarOuterSortingLine_disjoint hR d.1 e.1 d.2 e.2 hd x y hxy hx hy
      · obtain ⟨q,hqx,hq,hq'⟩ := axisReferenceDot_exists 1 φ.spin
          (planarHistory_reference_orders φ).2.1 (φ.ends 1) (axisPlanePoint 1 x)
        exact Finset.disjoint_left.mp hd
          (sosPlanarOuterSecondSortingDot_mem_pattern hR d.1 d.2 q x hqx hq hq' hx)
          (sosPlanarOuterSecondSortingDot_mem_pattern hR e.1 e.2 q y (hqx.trans hxy) hq hq' hy)
    obtain ⟨g,hg⟩ := w 0 i hn c
    have proveEq (τ : Cube → Bool)
        (he : witnessStages (φ := φ) 0 g = (τ,φ.spin)) :
        fiber i mid c = fiber i τ c := by
      funext k
      have hk := hg k
      change sosSortingSpinCount (fiber i mid c k) - sosSortingSpinCount (fiber i ref c k) =
        signed (witnessStages 0 g) (setCubeCoord c i k) at hk
      rw [he, hφ] at hk
      apply sortingSpinCount_injective
      change sosSortingSpinCount (fiber i mid c k) - sosSortingSpinCount (fiber i φ.spin c k) =
        sosSortingSpinCount (fiber i τ c k) - sosSortingSpinCount (fiber i φ.spin c k) at hk
      linarith
    cases g with
    | none => exact ⟨φ.spin, proveEq φ.spin rfl, φ.ends i, (planarHistory_reference_orders φ).2.1⟩
    | some h =>
      exact ⟨h.intermediate.val, proveEq h.intermediate.val rfl,
        planarHistory_state_ends h.intermediate i (φ.ends i), h.spinConstraints.2.2.1⟩
  have hH₀ : HasFiberEnds 0 mid := fun c => by
    obtain ⟨τ,he,hτ,_⟩ := hline 0 (Or.inl rfl) c
    rw [he]
    exact hτ c
  have hH₁ : HasFiberEnds 1 mid := fun c => by
    obtain ⟨τ,he,hτ,_⟩ := hline 1 (Or.inr rfl) c
    rw [he]
    exact hτ c
  have hHanti : AntitoneIn 1 mid := fun c => by
    obtain ⟨τ,he,_,hτ⟩ := hline 1 (Or.inr rfl) c
    have h₀ := congrFun he (cubeCoord c 1)
    have h₁ := congrFun he (cubeCoord c 1 + 1)
    change mid c = τ c at h₀
    change mid (stepCube c 1) = τ (stepCube c 1) at h₁
    rw [h₀,h₁]
    exact hτ c
  have outputs (j : Fin 2) (c : Cube) :
      ∃ a b : Cube → Bool,
        HasEnds (fiber (j.castAdd 1) a c) ∧ HasEnds (fiber (j.castAdd 1) b c) ∧
        charge (fiber (j.castAdd 1) a c) = charge (fiber (j.castAdd 1) b c) ∧
        ∀ k, signed (sortingStages j p) (setCubeCoord c (j.castAdd 1) k) =
          sosSortingSpinCount (fiber (j.castAdd 1) a c k) -
            sosSortingSpinCount (fiber (j.castAdd 1) b c k) := by
    obtain ⟨g,hg⟩ := w j (j.castAdd 1) (fun d e hd x y hxy hx hy =>
      change_disjoint hR d e hd j x y hxy hx hy) c
    cases g with
    | none => exact ⟨φ.spin,φ.spin,φ.ends _ c,φ.ends _ c,rfl,hg⟩
    | some h =>
      have hcharge := sosPlanarHistory_sortingLineCharges h c
      fin_cases j
      · exact ⟨_,_,hcharge.1.1,hcharge.1.2.1,hcharge.1.2.2,hg⟩
      · exact ⟨_,_,hcharge.2.1,hcharge.2.2.1,hcharge.2.2.2,hg⟩
  have hS₁ : HasFiberEnds 1 fin := fun c => by
    obtain ⟨a,b,ha,hb,_,he⟩ := outputs 1 c
    exact sortingEnds_of_signedWitness _ _ _ _ (hH₁ c) ha hb he
  have hrefEnds : HasFiberEnds 0 ref := by rw [hφ]; exact φ.ends 0
  have hrefAnti : AntitoneIn 0 ref := by rw [hφ]; exact (planarHistory_reference_orders φ).1
  intro j
  fin_cases j
  · exact ⟨hH₀,hrefEnds,hrefAnti,outputs 0⟩
  · exact ⟨hS₁,hH₁,hHanti,outputs 1⟩

end
end TiltedIsing.Impl.Transfer
end
