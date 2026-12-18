-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedEnvelopes
public import TiltedIsing.Impl.RG.MarkedActivityBound

/-! # Damped activities on the actual periodic mixed-coefficient carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Direction-labelled tiles are retained in the activity sums.
Decoding into the unordered carrier is used only for counting black-anchored
patterns. Positive physical periods keep the three neighbor labels distinct.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : Fintype (PeriodicTile n Θ₁ Θ₂) := Fintype.ofFinite _

/-- A physical pattern is extendable when it is contained in a compatible periodic
reference, the carrier of canonical coefficients in eq. (3.9) [`eq:mixed-coefficient`]; the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
def PeriodicPatternExtendable {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  ∃ φ : PeriodicFootprintReference n Θ₁ Θ₂,
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin

/-- Choose a compatible reference separately for each extendable pattern. The fallback
is used only off the coefficient carrier, which the pattern-family filter excludes
(eq. (3.9) [`eq:mixed-coefficient`]; the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def canonicalPeriodicReference {n Θ₁ Θ₂ : ℕ+} (fallback : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : PeriodicFootprintReference n Θ₁ Θ₂ :=
  if h : PeriodicPatternExtendable P then Classical.choose h else fallback

/-- A pattern lies in its selected reference exactly when it is extendable. -/
theorem canonicalPeriodicReference_compatible_iff {n Θ₁ Θ₂ : ℕ+}
    (fallback : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    ((P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ ''
      surfacePlaquetteImage (canonicalPeriodicReference fallback P).spin) ↔
      PeriodicPatternExtendable P := by
  constructor
  · intro h
    exact ⟨canonicalPeriodicReference fallback P,h⟩
  · intro h
    simpa only [canonicalPeriodicReference,dif_pos h] using Classical.choose_spec h

/-- Nonempty connected patterns evaluated in their chosen compatible references, without decomposition labels
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def periodicMarkedPatterns {n Θ₁ Θ₂ : ℕ+} (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂) :
    Finset (Finset (PeriodicTile n Θ₁ Θ₂)) :=
  Finset.univ.filter fun P => P.Nonempty ∧
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (ρ P).spin ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected

/-- Every member of the source activity family is nonempty. -/
theorem periodicMarkedPatterns_nonempty {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : P ∈ periodicMarkedPatterns ρ) : P.Nonempty :=
  (Finset.mem_filter.mp hP).2.1

/-- Decoding is injective across compatible references on positive physical tori. -/
theorem periodicMarkedPatterns_decode_injective {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂) :
    Set.InjOn (periodicTilePattern n Θ₁ Θ₂) (periodicMarkedPatterns ρ : Set _) := by
  intro P hP Q hQ he
  have hp := (Finset.mem_filter.mp hP).2.2.1
  have hq := (Finset.mem_filter.mp hQ).2.2.1
  have hi {e f : PeriodicTile n Θ₁ Θ₂} (he : e ∈ P) (hf : f ∈ Q)
      (hh : periodicTileEdge n Θ₁ Θ₂ e = periodicTileEdge n Θ₁ Θ₂ f) : e = f := by
    obtain ⟨a,ha,hea⟩ := hp he
    obtain ⟨b,hb,hfb⟩ := hq hf
    have heaB := projectPeriodicTile_black n Θ₁ Θ₂ a
      ((monotoneSurface_isPerfectMatching (ρ P).spin (ρ P).monotone (ρ P).ends).2.1 a ha)
    have hfbB := projectPeriodicTile_black n Θ₁ Θ₂ b
      ((monotoneSurface_isPerfectMatching (ρ Q).spin (ρ Q).monotone (ρ Q).ends).2.1 b hb)
    have heB : e.1.2 = true := by simpa [hea] using heaB
    have hfB : f.1.2 = true := by simpa [hfb] using hfbB
    have hbase : e.1 = f.1 := by
      rcases Sym2.eq_iff.mp hh with hh | hh
      · exact hh.1
      · have hx := congrArg Prod.snd hh.1
        simp [quotientNeighbor,heB,hfB] at hx
    apply Prod.ext hbase
    apply quotientNeighbor_injective_positive n Θ₁ Θ₂ e.1
    rcases Sym2.eq_iff.mp hh with hh | hh
    · simpa [hbase] using hh.2
    · have hx := congrArg Prod.snd hh.1
      simp [quotientNeighbor,heB,hfB] at hx
  apply Finset.Subset.antisymm
  · intro e heP
    have hm : periodicTileEdge n Θ₁ Θ₂ e ∈ periodicTilePattern n Θ₁ Θ₂ Q := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨e,heP,rfl⟩
    obtain ⟨f,hf,hef⟩ := Finset.mem_image.mp hm
    exact (hi heP hf hef.symm) ▸ hf
  · intro e heQ
    have hm : periodicTileEdge n Θ₁ Θ₂ e ∈ periodicTilePattern n Θ₁ Θ₂ P := by
      rw [he]
      exact Finset.mem_image.mpr ⟨e,heQ,rfl⟩
    obtain ⟨f,hf,hef⟩ := Finset.mem_image.mp hm
    exact ((hi hf heQ hef).symm) ▸ hf

/-- A physical rooted-size fiber is no larger than any family of decoded patterns
containing it. This is a counting helper; coefficients are not assumed bounded here. -/
theorem periodicMarkedPatterns_fiber_card_le {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (p : Finset (PeriodicTile n Θ₁ Θ₂) → Prop)
    (S : Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))))
    (hS : S.Finite)
    (hmem : ∀ P ∈ periodicMarkedPatterns ρ, v ∈ periodicPatternSupport n Θ₁ Θ₂ P →
      p P → P.card = s → periodicTilePattern n Θ₁ Θ₂ P ∈ S) :
    ((periodicMarkedPatterns ρ).filter (fun P =>
      v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ p P ∧ P.card = s)).card ≤ S.ncard := by
  let F := (periodicMarkedPatterns ρ).filter (fun P =>
    v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ p P ∧ P.card = s)
  have hi : Set.InjOn (periodicTilePattern n Θ₁ Θ₂) (F : Set _) :=
    (periodicMarkedPatterns_decode_injective ρ).mono (by intro P hP; exact (Finset.mem_filter.mp hP).1)
  have hs : (F.image (periodicTilePattern n Θ₁ Θ₂) : Set _) ⊆ S := by
    intro Q hQ
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hP,hv,hp,he⟩ := Finset.mem_filter.mp hP
    exact hmem P hP hv hp he
  calc
    F.card = (F.image (periodicTilePattern n Θ₁ Θ₂)).card := (Finset.card_image_iff.mpr hi).symm
    _ = (F.image (periodicTilePattern n Θ₁ Θ₂) : Set _).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hs hS

/-- The physical coefficient bounds make both parts finite before conversion
to real activities; no infinite coefficient is erased by `toReal` (eq. (3.11) [`eq:mixed-thin-bound`]). -/
theorem periodicMarkedActivities_finite :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂) (hR : 2 ≤ historyRadius β)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≠ ⊤ ∧
      periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≠ ⊤ := by
  obtain ⟨c,C,β₀,hc,hC,h⟩ := mixedEnvelopes_torusNumericalBounds
  refine ⟨β₀,?_⟩
  intro β hβ n Θ₁ Θ₂ φ hR P
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h β hβ n Θ₁ Θ₂ φ hR P).1,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h β hβ n Θ₁ Θ₂ φ hR P).2⟩

/-- The actual rooted enhanced damped sum, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Extended-real
coefficients are converted to reals; the source bound below also proves their finiteness. -/
def periodicMarkedRootActivity {n Θ₁ Θ₂ : ℕ+} (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (A ζ : ℝ)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : ℝ :=
  ∑ P ∈ (periodicMarkedPatterns ρ).filter (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
    ((periodicMixedThinCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P).toReal *
      Real.exp (A * P.card / 2) +
     (periodicMixedFatCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P).toReal) *
      Real.exp (-ζ * P.card)

/-- Physical mixed coefficients discharge every numerical and rooted-count ingredient
of the size-summation estimate. The torus entropy correction is included in ε. -/
theorem periodicMarkedRootActivity_le_of_mixedConclusions
    {β c C D ε : ℝ} {C₀ : ℕ} {hR : 2 ≤ historyRadius β}
    {hε : 0 < ε} {hr : 0 < historyRadius β / 2}
    (h : MixedTorusConclusions β c C D C₀ ε hR hε hr)
    (n Θ₁ Θ₂ : ℕ+) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (E ζ : ℝ) (hE : 0 ≤ E) (hfat : C * Real.exp (-β / 64) ≤ E)
    (hentropy : ε + D / flatTorusSystole n Θ₁ Θ₂ ≤ E)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hEζ : 4 * E ≤ ζ)
    (hthinHalf : (C₀ : ℝ) * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 2) ≤ 1 / 2)
    (hthinA : (C₀ : ℝ) * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 2) ≤
      Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    0 ≤ periodicMarkedRootActivity ρ β hR (c * β ^ (2 / 5 : ℝ)) ζ v ∧
    periodicMarkedRootActivity ρ β hR (c * β ^ (2 / 5 : ℝ)) ζ v ≤
      2 * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
        4 * ζ⁻¹ * Real.exp (-ζ * historyBudget β / 2) := by
  let ct := fun P => periodicMixedThinCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
    (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P
  let cf := fun P => periodicMixedFatCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
    (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P
  let A := c * β ^ (2 / 5 : ℝ)
  let S := (periodicMarkedPatterns ρ).filter (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P)
  let wt := fun P => (ct P).toReal * Real.exp (A * P.card / 2) * Real.exp (-ζ * P.card)
  let wf := fun P => (cf P).toReal * Real.exp (-ζ * P.card)
  have hct (P) : (ct P).toReal ≤ Real.exp (-A * P.card) :=
    (ENNReal.toReal_mono (by simp) (h.1 n Θ₁ Θ₂ (ρ P) P).2.1).trans_eq (by
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      dsimp [A]
      congr 1
      ring)
  have hcf (P) : (cf P).toReal ≤ Real.exp (E * P.card) := by
    apply ((ENNReal.toReal_mono (by simp) (h.1 n Θ₁ Θ₂ (ρ P) P).2.2.1).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_nonneg _))).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfat (Nat.cast_nonneg _))
  have hnct (P) (hp : wt P ≠ 0) : ct P ≠ 0 := by
    intro hz
    apply hp
    simp [wt,hz]
  have hncf (P) (hp : wf P ≠ 0) : cf P ≠ 0 := by
    intro hz
    apply hp
    simp [wf,hz]
  have htsize : ∀ P ∈ S, wt P ≠ 0 → 1 ≤ P.card := by
    intro P hP _
    exact Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
  have hfsize : ∀ P ∈ S, wf P ≠ 0 → historyBudget β ≤ P.card := by
    intro P hP hn
    exact ((h.1 n Θ₁ Θ₂ (ρ P) P).2.2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.2.2 (hncf P hn)).1
  have hwt : ∀ P ∈ S, wt P ≤ Real.exp (-A / 2) ^ P.card := by
    intro P _
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hct P)
      (Real.exp_nonneg (A * P.card / 2))) (Real.exp_nonneg (-ζ * P.card))
    apply hh.trans
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hd : -ζ * (P.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (Nat.cast_nonneg _)
    linarith
  have hwf : ∀ P ∈ S, wf P ≤ Real.exp (E - ζ) ^ P.card := by
    intro P _
    apply (mul_le_mul_of_nonneg_right (hcf P) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add,← Real.exp_nat_mul]
    congr 1
    ring
  have htcount (s : ℕ) :
      (((S.filter (fun P => wt P ≠ 0)).filter (fun P => P.card = s)).card : ℝ) ≤ (C₀ : ℝ) ^ s := by
    have hc := periodicMarkedPatterns_fiber_card_le ρ v s (fun P => wt P ≠ 0)
      (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ v s) (h.2.1 n Θ₁ Θ₂ v s).1
      (by
        intro P hP hv hp hs
        exact ⟨by rwa [periodicTilePattern_support],ρ P,periodicHmsosDefectActivity (ρ P) β,P,
          hs,rfl,(Finset.mem_filter.mp hP).2.2.2,hnct P hp⟩)
    have he : ((S.filter (fun P => wt P ≠ 0)).filter (fun P => P.card = s)) =
        (periodicMarkedPatterns ρ).filter (fun P =>
          v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ wt P ≠ 0 ∧ P.card = s) := by
      ext P
      simp only [S,Finset.mem_filter]
      tauto
    rw [he]
    exact_mod_cast hc.trans (h.2.1 n Θ₁ Θ₂ v s).2
  have hfcount (s : ℕ) :
      (((S.filter (fun P => wf P ≠ 0)).filter (fun P => P.card = s)).card : ℝ) ≤ Real.exp E ^ s := by
    by_cases hs : s = 0
    · subst s
      have hz : ((S.filter (fun P => wf P ≠ 0)).filter (fun P => P.card = 0)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro P hP
        have hz := (Finset.mem_filter.mp hP).2
        have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
        have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
        have := Finset.card_pos.mpr hne
        omega
      rw [hz]
      simp
    · let sp : ℕ+ := ⟨s,Nat.pos_of_ne_zero hs⟩
      have hc := periodicMarkedPatterns_fiber_card_le ρ v s (fun P => wf P ≠ 0)
        (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ v s) (h.2.2 n Θ₁ Θ₂ v sp).1
        (by
          intro P hP hv hp hs
          exact ⟨by rwa [periodicTilePattern_support],ρ P,periodicHmsosDefectActivity (ρ P) β,P,
            hs,rfl,(Finset.mem_filter.mp hP).2.2.2,hncf P hp⟩)
      have he : ((S.filter (fun P => wf P ≠ 0)).filter (fun P => P.card = s)) =
          (periodicMarkedPatterns ρ).filter (fun P =>
            v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ wf P ≠ 0 ∧ P.card = s) := by
        ext P
        simp only [S,Finset.mem_filter]
        tauto
      rw [he,← Real.exp_nat_mul]
      have hcR : (((periodicMarkedPatterns ρ).filter (fun P =>
          v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ wf P ≠ 0 ∧ P.card = s)).card : ℝ) ≤
          (rootedPeriodicMixedFatPatterns β hR n Θ₁ Θ₂ v s).ncard := by exact_mod_cast hc
      apply (hcR.trans (h.2.2 n Θ₁ Θ₂ v sp).2).trans
      apply Real.exp_le_exp.mpr
      change (ε + D / flatTorusSystole n Θ₁ Θ₂) * (s : ℝ) ≤ (s : ℝ) * E
      nlinarith [mul_le_mul_of_nonneg_right hentropy (Nat.cast_nonneg s)]
  have hb := markedSize_activitySum_le_of_bounds S Finset.card wt wf A (historyBudget β)
    C₀ E ζ (by positivity) (by unfold historyBudget; positivity) hE hζ hζ1 hEζ
    hthinHalf hthinA htsize hfsize hwt hwf htcount hfcount
  have heq : periodicMarkedRootActivity ρ β hR A ζ v = ∑ P ∈ S, (wt P + wf P) := by
    apply Finset.sum_congr rfl
    intro P _
    dsimp [wt,wf,ct,cf]
    ring
  rw [heq]
  exact ⟨Finset.sum_nonneg (fun P _ => by dsimp [wt,wf]; positivity),hb⟩

end
end TiltedIsing.Impl.RG
