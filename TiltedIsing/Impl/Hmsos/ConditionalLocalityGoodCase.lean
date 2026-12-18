-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedGas
public import TiltedIsing.Impl.Lozenge.GeometryConditionalLocalityNeighborhood
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicQuotientActivity
public import TiltedIsing.Impl.Lozenge.GeometryMixedThinNumerics
public import TiltedIsing.Impl.Tetris.QuotientOneStep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TiltedIsing.Impl.Lozenge.GeometryPeriodicDiameter
import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintConnectivity
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingCells

/-! # Thin two-copy activity bound for conditional locality

Source: the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open Filter Topology
open scoped BigOperators Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance conditionalGoodCaseSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
private noncomputable instance conditionalGoodCaseSiteFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (TransverseTorus n Θ₁ Θ₂) := by
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  exact Fintype.ofFinite _

/-- A support together with the copy in which it occurs. -/
abbrev HmsosGoodCaseAtom (n Θ₁ Θ₂ : ℕ+) :=
  Fin 2 × Finset (TransverseTorus n Θ₁ Θ₂)

/-- The two copies interact only within a color; in one color, the relation is the quotient hard-core relation on supports. -/
def hmsosGoodCaseCompatible {n Θ₁ Θ₂ : ℕ+}
    (a b : HmsosGoodCaseAtom n Θ₁ Θ₂) : Prop :=
  a.1 = b.1 → a.2 ≠ b.2 ∧
    ∀ v ∈ a.2, ∀ w ∈ b.2,
      ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w

/-- The actual HMSOS activity of a connected support, including its full internal spin-change
marks. The total atom type is a convenient finite carrier; disconnected subsets are assigned zero
activity, so they carry no mass in the support gas. -/
noncomputable def hmsosGoodCaseAtomActivity {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (a : HmsosGoodCaseAtom n Θ₁ Θ₂) : ENNReal :=
  if PeriodicSupportConnected a.2 then periodicHmsosDefectActivity φ β a.2 else 0

/-- The tagged finite collection of actual supports in a two-copy assignment. -/
noncomputable def hmsosGoodCaseMarkedAssignment {n Θ₁ Θ₂ : ℕ+}
    (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    Finset (HmsosGoodCaseAtom n Θ₁ Θ₂) := by
  classical
  exact Finset.univ.biUnion fun a : Fin 2 =>
    (F a).image fun D => (a, D)

/-- The rooted support family used in the quotient connected-set estimate. -/
def hmsosGoodCaseRootedSupports {n Θ₁ Θ₂ : ℕ+}
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) (m : ℕ) :
    Set (Finset (TransverseTorus n Θ₁ Θ₂)) :=
  {D | D.card = m ∧ PeriodicSupportConnected D ∧ ∃ v ∈ W, v ∈ D}

/-- The connected support count on a finite transverse quotient, including supports that wrap.
The graph has degree at most eight, so a rooted support of size `m` has at most `64^m` choices. -/
theorem hmsosGoodCase_rootedSupportCount {n Θ₁ Θ₂ : ℕ+}
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) (m : ℕ) :
    (hmsosGoodCaseRootedSupports W m).ncard ≤ W.card * 64 ^ m := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let G := quotientSupportGraph Q
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : G.LocallyFinite := by
    intro v
    let hfinite : (G.neighborSet v).Finite := Set.toFinite _
    letI : Finite (↥(G.neighborSet v)) := hfinite.to_subtype
    exact Fintype.ofFinite _
  have hsub : hmsosGoodCaseRootedSupports W m ⊆
      TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G W m := by
    intro D hD
    rcases hD with ⟨hcard, hconnected, v, hvW, hvD⟩
    exact ⟨hcard, (hconnected.quotientGraph), v, hvW, hvD⟩
  have hfinite :=
    TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite G W m
  have hncard := Set.ncard_le_ncard hsub hfinite
  have hdegree : ∀ v : TransverseQuotientSites Q, G.degree v ≤ 8 := by
    intro v
    letI : Fintype (G.neighborSet v) := Fintype.ofFinite _
    have hcount := quotientSupportGraph_neighborCount_le_eight Q v
    calc
      G.degree v = Fintype.card (G.neighborSet v) :=
        (SimpleGraph.card_neighborSet_eq_degree (G := G) v).symm
      _ = (G.neighborSet v : Set (TransverseQuotientSites Q)).ncard := by simp
      _ ≤ 8 := hcount
  have hrootBound :=
    TiltedIsing.Impl.Combinatorics.connectedSetCountOnRoots G 8 hdegree W m
  have hpower : 8 ^ (2 * (m - 1)) ≤ 64 ^ m := by
    have heq : 8 ^ (2 * (m - 1)) = 64 ^ (m - 1) := by
      rw [show 64 = 8 ^ 2 by norm_num, ← pow_mul]
    rw [heq]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1)
  calc
    (hmsosGoodCaseRootedSupports W m).ncard ≤
        (TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G W m).ncard := hncard
    _ ≤ W.card * 8 ^ (2 * (m - 1)) := hrootBound
    _ ≤ W.card * 64 ^ m := Nat.mul_le_mul_left W.card hpower

private theorem hmsosGoodCase_connected_subset_familyMember {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hDconn : PeriodicSupportConnected D)
    (E : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hEcompat : @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂) E)
    (hDsub : D ⊆ E.biUnion id) (E₀ : Finset (TransverseTorus n Θ₁ Θ₂))
    (hE₀ : E₀ ∈ E) (v : TransverseTorus n Θ₁ Θ₂)
    (hvD : v ∈ D) (hvE₀ : v ∈ E₀) : D ⊆ E₀ := by
  classical
  have hgraph :
      ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
        (D : Set (TransverseTorus n Θ₁ Θ₂))).Connected := hDconn.quotientGraph
  have hwalk : ∀ {a b : {x // x ∈ D}},
      ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
        (D : Set (TransverseTorus n Θ₁ Θ₂))).Walk a b →
      a.1 ∈ E₀ → b.1 ∈ E₀ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ha
    | @cons a b c hab p ih =>
        intro ha
        have hbD : b.1 ∈ D := b.2
        obtain ⟨E₁, hE₁, hbE₁⟩ := Finset.mem_biUnion.mp (hDsub hbD)
        have hbeq : E₁ = E₀ := by
          by_contra hne
          have hne' : E₀ ≠ E₁ := fun h => hne h.symm
          have hnot := hEcompat E₀ hE₀ E₁ hE₁ hne' a.1 ha b.1 hbE₁
          exact hnot hab.2
        subst E₁
        exact ih hbE₁
  intro w hw
  obtain ⟨p, hp⟩ := hgraph.exists_isPath ⟨v, hvD⟩ ⟨w, hw⟩
  exact hwalk p hvE₀

private theorem hmsosGoodCase_supportFamily_eq_of_union {n Θ₁ Θ₂ : ℕ+}
    (F G : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hFconn : ∀ D ∈ F, PeriodicSupportConnected D)
    (hGconn : ∀ D ∈ G, PeriodicSupportConnected D)
    (hFcompat : @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂) F)
    (hGcompat : @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂) G)
    (hunion : F.biUnion id = G.biUnion id) : F = G := by
  classical
  apply Finset.ext
  intro D
  constructor
  · intro hD
    obtain ⟨v, hvD⟩ := (hFconn D hD).1
    have hDsub : D ⊆ G.biUnion id := by
      intro w hw
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨D, hD, hw⟩
    obtain ⟨E, hE, hvE⟩ := Finset.mem_biUnion.mp (hDsub hvD)
    have hDE := hmsosGoodCase_connected_subset_familyMember D (hFconn D hD)
      G hGcompat hDsub E hE v hvD hvE
    have hEsub : E ⊆ F.biUnion id := by
      intro w hw
      rw [hunion]
      exact Finset.mem_biUnion.mpr ⟨E, hE, hw⟩
    have hED := hmsosGoodCase_connected_subset_familyMember E (hGconn E hE)
      F hFcompat hEsub D hD v hvE hvD
    have hEq : E = D := Finset.Subset.antisymm hED hDE
    simpa [hEq] using hE
  · intro hD
    obtain ⟨v, hvD⟩ := (hGconn D hD).1
    have hDsub : D ⊆ F.biUnion id := by
      intro w hw
      rw [hunion]
      exact Finset.mem_biUnion.mpr ⟨D, hD, hw⟩
    obtain ⟨E, hE, hvE⟩ := Finset.mem_biUnion.mp (hDsub hvD)
    have hDE := hmsosGoodCase_connected_subset_familyMember D (hGconn D hD)
      F hFcompat hDsub E hE v hvD hvE
    have hEsub : E ⊆ G.biUnion id := by
      intro w hw
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨E, hE, hw⟩
    have hED := hmsosGoodCase_connected_subset_familyMember E (hFconn E hE)
      G hGcompat hEsub D hD v hvE hvD
    have hEq : E = D := Finset.Subset.antisymm hED hDE
    simpa [hEq] using hE

/-- Encode the two copy-occupancies of every square in a connected union by three colors. -/
private noncomputable def hmsosGoodCaseColoring {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (TransverseTorus n Θ₁ Θ₂))
    (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hcover : U = (F 0).biUnion id ∪ (F 1).biUnion id) :
    ↥U → Fin 3 := fun v =>
  if h0 : v.1 ∈ (F 0).biUnion id then
    if h1 : v.1 ∈ (F 1).biUnion id then 2 else 0
  else 1

private theorem hmsosGoodCaseColoring_decode {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (TransverseTorus n Θ₁ Θ₂))
    (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hcover : U = (F 0).biUnion id ∪ (F 1).biUnion id)
    (v : ↥U) :
    (hmsosGoodCaseColoring U F hcover v = 0 ∨
      hmsosGoodCaseColoring U F hcover v = 2 ↔ v.1 ∈ (F 0).biUnion id) ∧
    (hmsosGoodCaseColoring U F hcover v = 1 ∨
      hmsosGoodCaseColoring U F hcover v = 2 ↔ v.1 ∈ (F 1).biUnion id) := by
  classical
  have hvunion : v.1 ∈ (F 0).biUnion id ∪ (F 1).biUnion id := by
    rw [← hcover]
    exact v.2
  by_cases h0 : v.1 ∈ (F 0).biUnion id <;>
    by_cases h1 : v.1 ∈ (F 1).biUnion id <;>
    simp [hmsosGoodCaseColoring, h0, h1] at hvunion ⊢

/-- Each three-coloring determines the connected, pairwise separated defect supports in both
copies. This is the source's `3^m` assignment count. -/
theorem hmsosGoodCase_assignmentCount {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (TransverseTorus n Θ₁ Θ₂)) :
    Nat.card {F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)) //
      (∀ a D, D ∈ F a → PeriodicSupportConnected D) ∧
      (∀ a, @QuotientActualSupportsCompatible
        (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) ∧
      U = (F 0).biUnion id ∪ (F 1).biUnion id} ≤ 3 ^ U.card := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  letI : Finite (TransverseTorus n Θ₁ Θ₂) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  let S := {F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)) //
    (∀ a D, D ∈ F a → PeriodicSupportConnected D) ∧
    (∀ a, @QuotientActualSupportsCompatible Q (F a)) ∧
    U = (F 0).biUnion id ∪ (F 1).biUnion id}
  let color : S → (↥U → Fin 3) := fun F =>
    hmsosGoodCaseColoring U F.1 F.2.2.2
  have hcolor : Function.Injective color := by
    intro F G hFG
    apply Subtype.ext
    have hcopy (a : Fin 2) : (F.1 a).biUnion id = (G.1 a).biUnion id := by
      ext v
      constructor
      · intro hv
        fin_cases a
        · have hvU : v ∈ U := by
            rw [F.2.2.2]
            exact Finset.mem_union.mpr (Or.inl hv)
          let vu : ↥U := ⟨v, hvU⟩
          have heq := congrFun hFG vu
          have hdecF := hmsosGoodCaseColoring_decode U F.1 F.2.2.2 vu
          have hdecG := hmsosGoodCaseColoring_decode U G.1 G.2.2.2 vu
          have hc : color F vu = 0 ∨ color F vu = 2 := hdecF.1.2 hv
          have hcG : color G vu = 0 ∨ color G vu = 2 := by rw [← heq]; exact hc
          exact hdecG.1.1 hcG
        · have hvU : v ∈ U := by
            rw [F.2.2.2]
            exact Finset.mem_union.mpr (Or.inr hv)
          let vu : ↥U := ⟨v, hvU⟩
          have heq := congrFun hFG vu
          have hdecF := hmsosGoodCaseColoring_decode U F.1 F.2.2.2 vu
          have hdecG := hmsosGoodCaseColoring_decode U G.1 G.2.2.2 vu
          have hc : color F vu = 1 ∨ color F vu = 2 := hdecF.2.2 hv
          have hcG : color G vu = 1 ∨ color G vu = 2 := by rw [← heq]; exact hc
          exact hdecG.2.1 hcG
      · intro hv
        fin_cases a
        · have hvU : v ∈ U := by
            rw [G.2.2.2]
            exact Finset.mem_union.mpr (Or.inl hv)
          let vu : ↥U := ⟨v, hvU⟩
          have heq := congrFun hFG vu
          have hdecF := hmsosGoodCaseColoring_decode U F.1 F.2.2.2 vu
          have hdecG := hmsosGoodCaseColoring_decode U G.1 G.2.2.2 vu
          have hc : color G vu = 0 ∨ color G vu = 2 := hdecG.1.2 hv
          have hcF : color F vu = 0 ∨ color F vu = 2 := by rw [heq]; exact hc
          exact hdecF.1.1 hcF
        · have hvU : v ∈ U := by
            rw [G.2.2.2]
            exact Finset.mem_union.mpr (Or.inr hv)
          let vu : ↥U := ⟨v, hvU⟩
          have heq := congrFun hFG vu
          have hdecF := hmsosGoodCaseColoring_decode U F.1 F.2.2.2 vu
          have hdecG := hmsosGoodCaseColoring_decode U G.1 G.2.2.2 vu
          have hc : color G vu = 1 ∨ color G vu = 2 := hdecG.2.2 hv
          have hcF : color F vu = 1 ∨ color F vu = 2 := by rw [heq]; exact hc
          exact hdecF.2.1 hcF
    have hfamily (a : Fin 2) : F.1 a = G.1 a := by
      apply hmsosGoodCase_supportFamily_eq_of_union
      · exact fun D hD => F.2.1 a D hD
      · exact fun D hD => G.2.1 a D hD
      · exact F.2.2.1 a
      · exact G.2.2.1 a
      · exact hcopy a
    apply funext
    intro a
    exact hfamily a
  letI : Fintype S := Fintype.ofFinite _
  calc
    Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (↥U → Fin 3) := Fintype.card_le_of_injective color hcolor
    _ = 3 ^ U.card := by simp [Fintype.card_fun]

/-- A specified two-copy support assignment is an occurrence event in the normalized
hard-core gas whose activities are the exact HMSOS defect activities. This is the deletion
bridge used before summing over the color assignments in the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]. -/
theorem hmsosConditionalLocality_markedAssignmentProbability_of_normalizer
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hconn : ∀ a D, D ∈ F a → PeriodicSupportConnected D)
    (_hcompat : ∀ a, @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂) (F a))
    (hpos : markedGasPartition (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) ≠ 0)
    (htop : markedGasPartition (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) ≠ ⊤) :
    (∑' G : {G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) //
        hmsosGoodCaseMarkedAssignment F ⊆ G.1},
      markedHardCoreGasPMF (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
        (hmsosGoodCaseAtomActivity φ β) hpos htop G.1) ≤
      ∏ a : Fin 2, ∏ D ∈ F a, periodicHmsosDefectActivity φ β D := by
  classical
  let J := hmsosGoodCaseMarkedAssignment F
  have hJprod :
      (∏ a ∈ J, hmsosGoodCaseAtomActivity φ β a) =
        ∏ a : Fin 2, ∏ D ∈ F a, periodicHmsosDefectActivity φ β D := by
    have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ Finset.univ,
        a ≠ b → Disjoint
          ((F a).image fun D => (a, D))
          ((F b).image fun D => (b, D)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨D, -, hDx⟩ := Finset.mem_image.mp hx
      obtain ⟨E, -, hEx⟩ := Finset.mem_image.mp hy
      have hcopy : a = b := congrArg Prod.fst (hDx.trans hEx.symm)
      exact hab hcopy
    have houter :
        (∏ a ∈ J, hmsosGoodCaseAtomActivity φ β a) =
          ∏ a : Fin 2, ∏ x ∈ (F a).image (fun D => (a, D)),
            hmsosGoodCaseAtomActivity φ β x := by
      dsimp [J, hmsosGoodCaseMarkedAssignment]
      rw [Finset.prod_biUnion hdisj]
    rw [houter]
    apply Finset.prod_congr rfl
    intro a ha
    let f : Finset (TransverseTorus n Θ₁ Θ₂) → HmsosGoodCaseAtom n Θ₁ Θ₂ :=
      fun D => (a, D)
    have hf : Function.Injective f := by
      intro D E h
      exact congrArg Prod.snd h
    have hmap :
      (∏ x ∈ (F a).image f, hmsosGoodCaseAtomActivity φ β x) =
          ∏ D ∈ F a, periodicHmsosDefectActivity φ β D := by
      rw [Finset.prod_image (f := fun x => hmsosGoodCaseAtomActivity φ β x)
        (g := f) hf.injOn]
      apply Finset.prod_congr rfl
      intro D hD
      simp [hmsosGoodCaseAtomActivity, f, hconn a D hD]
    exact hmap
  have hdelete := markedHardCoreGas_occurrence_le_product
    (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
    (hmsosGoodCaseAtomActivity φ β) J hpos htop
  calc
    _ ≤ ∏ a ∈ J, hmsosGoodCaseAtomActivity φ β a := by
      exact hdelete
    _ = ∏ a : Fin 2, ∏ D ∈ F a, periodicHmsosDefectActivity φ β D := hJprod

/-- Normalization of the finite support-indexed gas follows from the uniform bound on
the exact HMSOS activities. Disconnected support indices have zero activity by definition. -/
theorem hmsosGoodCaseMarkedGas_normalizer_pos_top {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hβ : Classical.choose periodicHmsosDefectActivity_bound ≤ β) :
    markedGasPartition (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) ≠ 0 ∧
    markedGasPartition (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) ≠ ⊤ := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  letI : Fintype (HmsosGoodCaseAtom n Θ₁ Θ₂) := inferInstance
  letI : DecidableEq (HmsosGoodCaseAtom n Θ₁ Θ₂) := Classical.decEq _
  letI : Fintype (Finset (HmsosGoodCaseAtom n Θ₁ Θ₂)) := inferInstance
  letI : Finite (MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂)) :=
    Finite.of_injective (fun G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) => G.1)
      Subtype.val_injective
  letI : Fintype (MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂)) :=
    Fintype.ofFinite _
  have hactivity (a : HmsosGoodCaseAtom n Θ₁ Θ₂) :
      hmsosGoodCaseAtomActivity φ β a ≠ ⊤ := by
    by_cases hc : PeriodicSupportConnected a.2
    · simp [hmsosGoodCaseAtomActivity, hc]
      have hbound := Classical.choose_spec periodicHmsosDefectActivity_bound
      have hfinite := hbound β hβ n Θ₁ Θ₂ φ a.2
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfinite
    · simp [hmsosGoodCaseAtomActivity, hc]
  have hfamily (G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂)) :
      markedGasFamilyWeight (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
        (hmsosGoodCaseAtomActivity φ β) G ≠ ⊤ := by
    unfold markedGasFamilyWeight
    apply ENNReal.prod_ne_top
    intro a ha
    exact hactivity a
  have htop : markedGasPartition (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) ≠ ⊤ := by
    rw [markedGasPartition, tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro G hG
    exact hfamily G
  have hpos : markedGasPartition (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) ≠ 0 := by
    rw [markedGasPartition, tsum_fintype]
    let G₀ : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) := ⟨∅, by simp⟩
    have hterm : 0 < markedGasFamilyWeight (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
        (hmsosGoodCaseAtomActivity φ β) G₀ := by
      simp [markedGasFamilyWeight, G₀]
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) =>
        markedGasFamilyWeight (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
          (hmsosGoodCaseAtomActivity φ β) G)
      (fun G hG => bot_le) (Finset.mem_univ G₀)
    exact ne_of_gt (hterm.trans_le (by simpa using hle))
  exact ⟨hpos, htop⟩

/-- The normalized support gas for the two periodic HMSOS copies above the activity threshold. -/
noncomputable def hmsosGoodCaseMarkedGasPMF {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) :
    PMF (MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂)) := by
  classical
  by_cases hβ : Classical.choose periodicHmsosDefectActivity_bound ≤ β
  · let hnorm := hmsosGoodCaseMarkedGas_normalizer_pos_top φ β hβ
    exact markedHardCoreGasPMF (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
      (hmsosGoodCaseAtomActivity φ β) hnorm.1 hnorm.2
  · exact PMF.pure ⟨∅, by simp⟩

/-- The total support cardinality over the two copies of a disagreement component. -/
private def hmsosGoodCaseTotalSupportSize {n Θ₁ Θ₂ : ℕ+}
    (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : ℕ :=
  ∑ a : Fin 2, ∑ D ∈ F a, D.card

/-- In a thin connected two-copy component, the summed support activity pays at least one
Boltzmann factor per square and at most two entropic factors per square. -/
theorem hmsosConditionalLocality_goodCaseActivityProduct :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (U : Finset (TransverseTorus n Θ₁ Θ₂))
        (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
        (∀ a D, D ∈ F a → PeriodicSupportConnected D) →
        (∀ a, @QuotientActualSupportsCompatible
          (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) →
        (∀ a D, D ∈ F a → D ⊆ U) →
        U = (F 0).biUnion id ∪ (F 1).biUnion id →
        ((periodicFootprintPattern φ U).card : ℝ) <
          historyBudget β * U.card →
        (∏ a : Fin 2, ∏ D ∈ F a, periodicHmsosDefectActivity φ β D) ≤
          ENNReal.ofReal (Real.exp (-β / 2 * U.card)) := by
  obtain ⟨βact, hact⟩ := periodicHmsosDefectActivity_bound
  have hdecay : Tendsto (fun β : ℝ => Real.sqrt β * Real.exp (-β / 64))
      atTop (𝓝 0) := by
    convert (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (1 / 2 : ℝ) (1 / 64 : ℝ) (by norm_num)) using 1
    funext β
    rw [Real.sqrt_eq_rpow]
    congr 1
    congr 1
    ring
  obtain ⟨C, hCpos, hneighbor⟩ := hmsosConditionalLocality_neighborhoodBound
  have hCcast : (0 : ℝ) < C := by exact_mod_cast hCpos
  have hevent : ∀ᶠ β : ℝ in atTop,
      4 * C * Real.sqrt β * Real.exp (-β / 64) < 1 := by
    have hsmall := hdecay.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * C) by positivity))
    filter_upwards [hsmall] with β hb
    have hmul := mul_lt_mul_of_pos_left hb (by positivity : (0 : ℝ) < 4 * C)
    calc
      4 * C * Real.sqrt β * Real.exp (-β / 64) <
          4 * C * (1 / (4 * C)) := by nlinarith
      _ = 1 := by field_simp
  obtain ⟨βexp, hexp⟩ := eventually_atTop.1 hevent
  let β₀ := max βact (max 1 (max βexp (4 * (2 * Real.log 2 + 1))))
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ U F hconn hcompat hsub hcover hthin
  have hβact : βact ≤ β := (le_max_left _ _).trans hβ
  have hβone : 1 ≤ β :=
    (le_max_left 1 _).trans ((le_max_right βact _).trans hβ)
  have hβexp : βexp ≤ β :=
    (le_max_left βexp _).trans
      ((le_max_right 1 _).trans ((le_max_right βact _).trans hβ))
  have hdecayβ := hexp β hβexp
  have hBnonneg : 0 ≤ historyBudget β := by
    unfold historyBudget
    positivity
  have hBbound : historyBudget β ≤ 2 * Real.sqrt β :=
    historyBudget_le_two_sqrt hβone
  have hBexp : 2 * C * historyBudget β * Real.exp (-β / 64) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hBbound (by positivity : (0 : ℝ) ≤ 2 * C)
    have hmulB : 2 * C * historyBudget β ≤ 4 * C * Real.sqrt β := by
      nlinarith
    have hdecayβ := hexp β hβexp
    exact le_of_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hmulB (Real.exp_nonneg (-β / 64))) hdecayβ)
  have hlarge : 4 * (2 * Real.log 2 + 1) ≤ β :=
    (le_max_right βexp _).trans
      ((le_max_right 1 _).trans ((le_max_right βact _).trans hβ))
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) hβone
  have htwoCopy := hneighbor n Θ₁ Θ₂ φ U F hconn hcompat hsub
  have hArr := htwoCopy.2 (historyBudget β) hthin
  have hArr' :
      (∑ a : Fin 2, ∑ D ∈ F a,
        (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight D : ℝ)) < (C : ℝ) * historyBudget β * U.card := by
    simpa using hArr
  have htotalLower : U.card ≤ hmsosGoodCaseTotalSupportSize F := by
    classical
    let U0 := (F 0).biUnion id
    let U1 := (F 1).biUnion id
    have hU : U = U0 ∪ U1 := hcover
    have hcard : U.card ≤ U0.card + U1.card := by
      rw [hU]
      exact Finset.card_union_le _ _
    have h0 : U0.card ≤ ∑ D ∈ F 0, D.card := by
      simpa [U0] using (Finset.card_biUnion_le (s := F 0) (t := id))
    have h1 : U1.card ≤ ∑ D ∈ F 1, D.card := by
      simpa [U1] using (Finset.card_biUnion_le (s := F 1) (t := id))
    dsimp [hmsosGoodCaseTotalSupportSize]
    simpa [U0, U1] using hcard.trans (Nat.add_le_add h0 h1)
  have htotalNonempty :
      ∀ a : Fin 2, ∀ D ∈ F a, 1 ≤ D.card := by
    intro a D hD
    exact Finset.card_pos.mpr (hconn a D hD).1
  have hsumExponent :
      (∑ a : Fin 2, ∑ D ∈ F a,
        (2 * Real.exp (-β / 64) *
            (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
              φ.quotientHeight D : ℝ) -
          β * (D.card : ℝ) + 2 * Real.log 2 * D.card)) ≤
        (-β + 2 * Real.log 2) * U.card +
          (2 * C : ℝ) * historyBudget β * U.card * Real.exp (-β / 64) := by
    have hsizeReal :
        (U.card : ℝ) ≤ ∑ a : Fin 2, ∑ D ∈ F a, (D.card : ℝ) := by
      dsimp [hmsosGoodCaseTotalSupportSize] at htotalLower
      exact_mod_cast htotalLower
    let arrSum : ℝ := ∑ a : Fin 2, ∑ D ∈ F a,
      (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight D : ℝ)
    let sizeSum : ℝ := ∑ a : Fin 2, ∑ D ∈ F a, (D.card : ℝ)
    have harr :
        (∑ a : Fin 2, ∑ D ∈ F a,
          (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight D : ℝ)) < (C : ℝ) * historyBudget β * U.card := hArr'
    have hcoef : 0 ≤ β - 2 * Real.log 2 := by
      have hlog : Real.log 2 ≤ 1 := by
        have := Real.add_one_le_exp (Real.log 2)
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      nlinarith [hlarge]
    have hsumIdent :
        (∑ a : Fin 2, ∑ D ∈ F a,
          (2 * Real.exp (-β / 64) *
              (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                φ.quotientHeight D : ℝ) -
            β * (D.card : ℝ) + 2 * Real.log 2 * D.card)) =
          2 * Real.exp (-β / 64) * arrSum +
            (-β + 2 * Real.log 2) * sizeSum := by
      calc
        _ = ∑ a : Fin 2, ∑ D ∈ F a,
              (2 * Real.exp (-β / 64) *
                  (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                    φ.quotientHeight D : ℝ) +
                (-β + 2 * Real.log 2) * D.card) := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro D hD
              ring
        _ = 2 * Real.exp (-β / 64) * arrSum +
              (-β + 2 * Real.log 2) * sizeSum := by
              dsimp [arrSum, sizeSum]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.mul_sum, mul_add]
    have hArrTerm :
        2 * Real.exp (-β / 64) * arrSum ≤
          (2 * C : ℝ) * historyBudget β * U.card * Real.exp (-β / 64) := by
      calc
        _ ≤ 2 * Real.exp (-β / 64) * ((C : ℝ) * historyBudget β * U.card) :=
          mul_le_mul_of_nonneg_left harr.le (by positivity)
        _ = _ := by ring
    have hsizeNeg := mul_le_mul_of_nonpos_left hsizeReal (by linarith :
      -β + 2 * Real.log 2 ≤ 0)
    have hsumSize :
        (-β + 2 * Real.log 2) * sizeSum ≤
          (-β + 2 * Real.log 2) * U.card := by
      simpa [sizeSum] using hsizeNeg
    rw [hsumIdent]
    calc
      _ ≤ (2 * C : ℝ) * historyBudget β * U.card * Real.exp (-β / 64) +
          (-β + 2 * Real.log 2) * U.card := add_le_add hArrTerm hsumSize
      _ = _ := by ring
  have hnumeric :
      (-β + 2 * Real.log 2) * U.card +
        (2 * C : ℝ) * historyBudget β * U.card * Real.exp (-β / 64) ≤
          -β / 2 * U.card := by
    have hcoeff : 2 * Real.log 2 +
        (2 * C : ℝ) * historyBudget β * Real.exp (-β / 64) ≤ β / 2 := by
      have hlog : Real.log 2 ≤ 1 := by
        have := Real.add_one_le_exp (Real.log 2)
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      nlinarith [hlarge, hBexp, hβpos]
    have hmnonneg : 0 ≤ (U.card : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hmnonneg]
  have hprod :
      (∏ a : Fin 2, ∏ D ∈ F a, periodicHmsosDefectActivity φ β D) ≤
        ENNReal.ofReal (Real.exp (-β / 2 * U.card)) := by
    calc
      _ ≤ ∏ a : Fin 2, ∏ D ∈ F a,
          ENNReal.ofReal (Real.exp
            (2 * Real.exp (-β / 64) *
              (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                φ.quotientHeight D : ℝ) -
            β * (D.card : ℝ) + 2 * Real.log 2 * D.card)) := by
        apply Finset.prod_le_prod' 
        intro a ha
        apply Finset.prod_le_prod'
        intro D hD
        have hbound := hact β hβact n Θ₁ Θ₂ φ D
        have hcard : 1 ≤ D.card := htotalNonempty a D hD
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hDreal : (1 : ℝ) ≤ D.card := by exact_mod_cast hcard
        have hpow : Real.log 2 ≤ 2 * Real.log 2 * D.card := by
          have hfirst := mul_le_mul_of_nonneg_left hDreal hlog
          have hsecond := mul_le_mul_of_nonneg_right
            (show Real.log 2 ≤ 2 * Real.log 2 by nlinarith) (by positivity : (0 : ℝ) ≤ D.card)
          nlinarith
        have hfactor : 2 * Real.exp
            (2 * Real.exp (-β / 64) *
              (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                φ.quotientHeight D : ℝ) - β * D.card) ≤
              Real.exp (2 * Real.exp (-β / 64) *
                (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                  φ.quotientHeight D : ℝ) - β * D.card +
                  2 * Real.log 2 * D.card) := by
          calc
            _ = Real.exp (Real.log 2 +
                (2 * Real.exp (-β / 64) *
                  (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                    φ.quotientHeight D : ℝ) - β * D.card)) := by
              rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hpow])
        exact (hbound.trans (ENNReal.ofReal_le_ofReal hfactor))
      _ = ENNReal.ofReal (Real.exp
          (∑ a : Fin 2, ∑ D ∈ F a,
            (2 * Real.exp (-β / 64) *
                (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                  φ.quotientHeight D : ℝ) -
              β * (D.card : ℝ) + 2 * Real.log 2 * D.card))) := by
        have hInner (a : Fin 2) :
            (∏ D ∈ F a, ENNReal.ofReal (Real.exp
              (2 * Real.exp (-β / 64) *
                (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                  φ.quotientHeight D : ℝ) - β * D.card +
                2 * Real.log 2 * D.card))) =
              ENNReal.ofReal (∏ D ∈ F a, Real.exp
                (2 * Real.exp (-β / 64) *
                  (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                    φ.quotientHeight D : ℝ) - β * D.card +
                  2 * Real.log 2 * D.card)) := by
          symm
          exact ENNReal.ofReal_prod_of_nonneg (fun D hD => Real.exp_nonneg _)
        have hOuter :
            (∏ a : Fin 2, ENNReal.ofReal (∏ D ∈ F a, Real.exp
              (2 * Real.exp (-β / 64) *
                (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                  φ.quotientHeight D : ℝ) - β * D.card +
                2 * Real.log 2 * D.card))) =
              ENNReal.ofReal (∏ a : Fin 2, ∏ D ∈ F a, Real.exp
                (2 * Real.exp (-β / 64) *
                  (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                    φ.quotientHeight D : ℝ) - β * D.card +
                  2 * Real.log 2 * D.card)) := by
          symm
          exact ENNReal.ofReal_prod_of_nonneg (fun a ha =>
            Finset.prod_nonneg fun D hD => Real.exp_nonneg _)
        calc
          _ = ∏ a : Fin 2, ENNReal.ofReal (∏ D ∈ F a, Real.exp
                (2 * Real.exp (-β / 64) *
                  (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                    φ.quotientHeight D : ℝ) - β * D.card +
                  2 * Real.log 2 * D.card)) := by
                apply Finset.prod_congr rfl
                intro a ha
                exact hInner a
          _ = ENNReal.ofReal (∏ a : Fin 2, ∏ D ∈ F a, Real.exp
                (2 * Real.exp (-β / 64) *
                  (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                    φ.quotientHeight D : ℝ) - β * D.card +
                  2 * Real.log 2 * D.card)) := hOuter
          _ = ENNReal.ofReal (Real.exp
                (∑ a : Fin 2, ∑ D ∈ F a,
                  (2 * Real.exp (-β / 64) *
                    (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
                      φ.quotientHeight D : ℝ) - β * D.card +
                    2 * Real.log 2 * D.card))) := by
                congr 1
                simp only [← Real.exp_sum]
      _ ≤ ENNReal.ofReal (Real.exp (-β / 2 * U.card)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact hsumExponent.trans hnumeric
  exact hprod

/-- The covered footprint of a connected union has quotient diameter at most five times its
number of lozenges. This is the source's connected-pattern estimate, including wrapping unions
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_goodCaseFootprintDiameterBound
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset (TransverseTorus n Θ₁ Θ₂)) (hU : PeriodicSupportConnected U) :
    periodicCoveredDiameter n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ U)) ≤
      5 * (periodicFootprintPattern φ U).card := by
  classical
  let V := periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ U)
  let s := (periodicFootprintPattern φ U).card
  by_cases hs : s = 0
  · have hP : periodicFootprintPattern φ U = ∅ := Finset.card_eq_zero.mp hs
    simp [periodicCoveredDiameter, V, s, hP, periodicCoveredSupportRegion]
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    have hconn : ((honeycombTorus n Θ₁ Θ₂).induce (V : Set _)).Connected := by
      simpa [V] using periodicFootprintPattern_connected φ U hU
    have hreg := periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ V
    have hdiam : periodicCoveredDiameter n Θ₁ Θ₂ V ≤ (V.card : ℝ) + 3 := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hxy := quotientAnchorRegion_pair_dist_le V hconn (hreg hx) (hreg hy)
      change flatTorusDist n Θ₁ Θ₂ x y ≤ _
      exact_mod_cast hxy
    have hVcard : V.card ≤ 2 * s := by
      dsimp [V, s]
      exact periodicPatternSupport_card_le n Θ₁ Θ₂ _
    have hVcardR : (V.card : ℝ) ≤ 2 * s := by exact_mod_cast hVcard
    have hsreal : (1 : ℝ) ≤ s := by exact_mod_cast hspos
    dsimp [V, s] at hdiam ⊢
    nlinarith

/-- Diameter reaching radius `r` in the thin case forces support size at least a constant
multiple of `r / B`, including on the quotient torus. -/
theorem hmsosConditionalLocality_goodCaseSupportSizeLowerBound
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset (TransverseTorus n Θ₁ Θ₂)) (B r : ℝ)
    (hconn : PeriodicSupportConnected U)
    (hB : 0 < B)
    (hdiam : r / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ U)))
    (hthin : ((periodicFootprintPattern φ U).card : ℝ) < B * U.card) :
    r / (10 * B) < U.card := by
  have hsize := hmsosConditionalLocality_goodCaseFootprintDiameterBound φ U hconn
  have hdiam' : r / 2 ≤ 5 * (periodicFootprintPattern φ U).card :=
    hdiam.trans (by exact_mod_cast hsize)
  have hthin' : 5 * (periodicFootprintPattern φ U).card < 5 * B * U.card := by
    nlinarith [hthin]
  have hprod : r / 2 < 5 * B * U.card := hdiam'.trans_lt hthin'
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * B)).2
  nlinarith

private theorem ennreal_tsum_geometric_from (q : ℝ) (N : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, ENNReal.ofReal (25 * q ^ (N + k))) =
      ENNReal.ofReal (25 * q ^ N / (1 - q)) := by
  have hsum : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hshift : Summable (fun k : ℕ => q ^ (N + k)) := by
    simpa [pow_add] using hsum.mul_left (q ^ N)
  have hshift25 : Summable (fun k : ℕ => 25 * q ^ (N + k)) := hshift.mul_left 25
  have hreal : (∑' k : ℕ, 25 * q ^ (N + k)) = 25 * q ^ N / (1 - q) := by
    calc
      _ = 25 * (∑' k : ℕ, q ^ (N + k)) := tsum_mul_left
      _ = 25 * (q ^ N * ∑' k : ℕ, q ^ k) := by
        congr 1
        calc
          _ = ∑' k : ℕ, q ^ N * q ^ k := by
            apply tsum_congr
            intro k
            rw [pow_add]
          _ = q ^ N * ∑' k : ℕ, q ^ k := Summable.tsum_mul_left (q ^ N) hsum
      _ = 25 * q ^ N / (1 - q) := by
        rw [tsum_geometric_of_lt_one hq0 hq1]
        ring
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (by norm_num) (pow_nonneg hq0 _)) hshift25]
  exact congrArg ENNReal.ofReal hreal

/-- The source's geometric tail after the `3^m` assignments and `25·64^m` rooted support
count are combined with the fixed-assignment deletion estimate. -/
theorem hmsosConditionalLocality_goodCaseGeometricTail :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β → ∀ (B r : ℝ), 0 < B →
      let N := ⌈r / (10 * B)⌉₊
      (∑' k : ℕ, ENNReal.ofReal
        (25 * (192 : ℝ) ^ (N + k) *
          Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (50 * Real.exp (-β * r / (40 * B))) := by
  let β₀ : ℝ := max (4 * Real.log 192) (4 * Real.log 2)
  refine ⟨β₀, ?_⟩
  intro β hβ B r hB N
  have hβpos : 0 < β := by
    have hlog : 0 < Real.log 192 := Real.log_pos (by norm_num)
    have hleft : 4 * Real.log 192 ≤ β := (le_max_left _ _).trans hβ
    nlinarith
  have hthreshold : 4 * Real.log 192 ≤ β := (le_max_left _ _).trans hβ
  have hthreshold2 : 4 * Real.log 2 ≤ β := (le_max_right _ _).trans hβ
  let q : ℝ := 192 * Real.exp (-β / 2)
  have hq0 : 0 ≤ q := by positivity
  have h192 : 192 ≤ Real.exp (β / 4) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 192)]
    exact Real.exp_le_exp.mpr (by nlinarith [hthreshold])
  have hqbound : q ≤ Real.exp (-β / 4) := by
    dsimp [q]
    calc
      192 * Real.exp (-β / 2) ≤ Real.exp (β / 4) * Real.exp (-β / 2) :=
        mul_le_mul_of_nonneg_right h192 (Real.exp_nonneg _)
      _ = Real.exp (-β / 4) := by rw [← Real.exp_add]; congr 1 <;> ring
  have hhalf : Real.exp (-β / 4) ≤ 1 / 2 := by
    calc
      Real.exp (-β / 4) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hthreshold2])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hqhalf : q ≤ 1 / 2 := hqbound.trans hhalf
  have hq1 : q < 1 := lt_of_le_of_lt hqhalf (by norm_num)
  have hN : r / (10 * B) ≤ (N : ℝ) := by
    dsimp [N]
    exact Nat.le_ceil _
  have htail := ennreal_tsum_geometric_from q N hq0 hq1
  have hqpow : q ^ N ≤ Real.exp (-β / 4 * (N : ℝ)) := by
    calc
      q ^ N ≤ (Real.exp (-β / 4)) ^ N := pow_le_pow_left₀ hq0 hqbound N
      _ = Real.exp (-β / 4 * (N : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hexponent : -β / 4 * (N : ℝ) ≤ -β * r / (40 * B) := by
    have hmul := mul_le_mul_of_nonpos_left hN (by linarith : -β / 4 ≤ 0)
    have hden : 0 < 40 * B := by positivity
    have hscaled : (-β / 4) * (r / (10 * B)) = -β * r / (40 * B) := by
      field_simp
      ring
    rw [hscaled] at hmul
    exact hmul
  have hqexp : q ^ N ≤ Real.exp (-β * r / (40 * B)) :=
    hqpow.trans (Real.exp_le_exp.mpr hexponent)
  have hdenom : 0 < 1 - q := by linarith
  have hfrac : 1 / (1 - q) ≤ 2 := by
    apply (div_le_iff₀ hdenom).2
    linarith
  have hreal : 25 * q ^ N / (1 - q) ≤ 50 * Real.exp (-β * r / (40 * B)) := by
    calc
      25 * q ^ N / (1 - q) = 25 * q ^ N * (1 / (1 - q)) := by ring
      _ ≤ 25 * q ^ N * 2 := by gcongr
      _ ≤ 50 * Real.exp (-β * r / (40 * B)) := by nlinarith [hqexp]
  have hsum : (∑' k : ℕ, ENNReal.ofReal (25 * q ^ (N + k))) ≤
      ENNReal.ofReal (50 * Real.exp (-β * r / (40 * B))) := by
    rw [htail]
    exact ENNReal.ofReal_le_ofReal hreal
  have hterm (m : ℕ) :
      25 * (192 : ℝ) ^ m * Real.exp (-β / 2 * (m : ℝ)) = 25 * q ^ m := by
    have hexp : Real.exp (-β / 2 * (m : ℝ)) = (Real.exp (-β / 2)) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, show q = 192 * Real.exp (-β / 2) by rfl, mul_pow]
    ring
  apply le_trans _ hsum
  apply ENNReal.tsum_le_tsum
  intro k
  rw [hterm (N + k)]

/-- A specified thin two-copy support assignment has the source's exponential activity cost
under the normalized support gas (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). The gas atoms are connected supports and
their activities sum over the full isolated spin-change marks. -/
theorem hmsosConditionalLocality_goodCaseAssignmentProbability :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (U : Finset (TransverseTorus n Θ₁ Θ₂))
        (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
        (∀ a D, D ∈ F a → PeriodicSupportConnected D) →
        (∀ a, @QuotientActualSupportsCompatible
          (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) →
        (∀ a D, D ∈ F a → D ⊆ U) →
        U = (F 0).biUnion id ∪ (F 1).biUnion id →
        ((periodicFootprintPattern φ U).card : ℝ) < historyBudget β * U.card →
        (∑' G : {G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) //
            hmsosGoodCaseMarkedAssignment F ⊆ G.1},
          hmsosGoodCaseMarkedGasPMF φ β G.1) ≤
          ENNReal.ofReal (Real.exp (-β / 2 * U.card)) := by
  let βact := Classical.choose periodicHmsosDefectActivity_bound
  obtain ⟨βprod, hprod⟩ := hmsosConditionalLocality_goodCaseActivityProduct
  let β₀ := max βact βprod
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ U F hconn hcompat hsub hcover hthin
  have hβact : βact ≤ β := (le_max_left _ _).trans hβ
  have hβprod : βprod ≤ β := (le_max_right _ _).trans hβ
  let hnorm := hmsosGoodCaseMarkedGas_normalizer_pos_top φ β hβact
  have hdelete := hmsosConditionalLocality_markedAssignmentProbability_of_normalizer
    φ β F hconn hcompat hnorm.1 hnorm.2
  have hactivity := hprod β hβprod n Θ₁ Θ₂ φ U F hconn hcompat hsub hcover hthin
  have hpmf : hmsosGoodCaseMarkedGasPMF φ β =
      markedHardCoreGasPMF (@hmsosGoodCaseCompatible n Θ₁ Θ₂)
        (hmsosGoodCaseAtomActivity φ β) hnorm.1 hnorm.2 := by
    unfold hmsosGoodCaseMarkedGasPMF
    rw [dif_pos hβact]
  rw [hpmf]
  exact hdelete.trans hactivity

/-- Connected two-copy support assignments whose union is exactly `U`. -/
abbrev HmsosGoodCaseAssignments {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (TransverseTorus n Θ₁ Θ₂)) :=
  {F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)) //
    (∀ a D, D ∈ F a → PeriodicSupportConnected D) ∧
    (∀ a, @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) ∧
    U = (F 0).biUnion id ∪ (F 1).biUnion id}

/-- Thin, wide, connected unions rooted in a prescribed set of transverse squares. -/
abbrev HmsosGoodCaseThinRootedSupport {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B r : ℝ)
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) (m : ℕ) :=
  {U : Finset (TransverseTorus n Θ₁ Θ₂) //
    hmsosGoodCaseRootedSupports W m U ∧
    ((periodicFootprintPattern φ U).card : ℝ) < B * U.card ∧
    r / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ U))}

/-- Probability that the complete two-copy support gas contains one specified two-copy
assignment. Its activities sum over every periodic spin-change mark on each support. -/
noncomputable def hmsosGoodCaseAssignmentOccurrenceMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : ENNReal :=
  ∑' G : {G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) //
      hmsosGoodCaseMarkedAssignment F ⊆ G.1},
    hmsosGoodCaseMarkedGasPMF φ β G.1

/-- The per-root sum of the complete-gas probabilities of all thin, boundary-reaching
two-copy support assignments, grouped by union size. -/
noncomputable def hmsosGoodCaseThinRootedMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B r : ℝ)
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) : ENNReal := by
  classical
  let N := ⌈r / (10 * B)⌉₊
  exact ∑' k : ℕ,
    ∑' U : HmsosGoodCaseThinRootedSupport φ B r W (N + k),
      ∑' F : HmsosGoodCaseAssignments U.1,
        hmsosGoodCaseAssignmentOccurrenceMass φ β F.1

private theorem ennreal_tsum_le_card_mul {α : Type*} [Fintype α]
    (f : α → ENNReal) (e : ENNReal) (hf : ∀ a, f a ≤ e) :
    (∑' a : α, f a) ≤ (Fintype.card α : ENNReal) * e := by
  rw [tsum_fintype]
  calc
    (∑ a : α, f a) ≤ ∑ _a : α, e := Finset.sum_le_sum fun a _ => hf a
    _ = (Fintype.card α : ENNReal) * e := by simp [mul_comm]

/-- The complete periodic two-copy gas has the source's per-root thin-component tail.
The finite sum is over the full support gas; no radius restriction is imposed on its atoms. -/
theorem hmsosConditionalLocality_goodCaseRootMass :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (W : Finset (TransverseTorus n Θ₁ Θ₂)) (r : ℝ), W.card ≤ 25 →
        hmsosGoodCaseThinRootedMass φ β (historyBudget β) r W ≤
          ENNReal.ofReal
            (50 * Real.exp (-β * r / (40 * historyBudget β))) := by
  obtain ⟨βassign, hassign⟩ := hmsosConditionalLocality_goodCaseAssignmentProbability
  obtain ⟨βtail, htail⟩ := hmsosConditionalLocality_goodCaseGeometricTail
  let β₀ := max 1 (max βassign βtail)
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ W r hW
  have hβ₀ : max 1 (max βassign βtail) ≤ β := by simpa [β₀] using hβ
  have hβhigh : max βassign βtail ≤ β := (le_max_right _ _).trans hβ₀
  have hβassign : βassign ≤ β := (le_max_left _ _).trans hβhigh
  have hβtail : βtail ≤ β := (le_max_right _ _).trans hβhigh
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hβ₀)
  have hBpos : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hβpos))
  let N := ⌈r / (10 * historyBudget β)⌉₊
  have hGeom := htail β hβtail (historyBudget β) r hBpos
  have hterm (k : ℕ) :
      (∑' U : HmsosGoodCaseThinRootedSupport φ (historyBudget β) r W (N + k),
        ∑' F : HmsosGoodCaseAssignments U.1,
          hmsosGoodCaseAssignmentOccurrenceMass φ β F.1) ≤
        ENNReal.ofReal
          (25 * (192 : ℝ) ^ (N + k) *
            Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
    let USet : Set (Finset (TransverseTorus n Θ₁ Θ₂)) :=
      {U | hmsosGoodCaseRootedSupports W (N + k) U ∧
        ((periodicFootprintPattern φ U).card : ℝ) < historyBudget β * U.card ∧
        r / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ U))}
    let UType := ↥USet
    letI : Fintype UType := Fintype.ofFinite _
    have hUcount : (Fintype.card UType : ℝ) ≤ 25 * 64 ^ (N + k) := by
      have hcardN : Fintype.card UType = USet.ncard := by
        simpa [UType, USet, HmsosGoodCaseThinRootedSupport] using
          (Set.fintypeCard_eq_ncard USet)
      rw [hcardN]
      have hsub : USet ⊆ hmsosGoodCaseRootedSupports W (N + k) := by
        intro U hU
        exact hU.1
      have hfinite := Set.toFinite (hmsosGoodCaseRootedSupports W (N + k))
      have hroot := hmsosGoodCase_rootedSupportCount W (N + k)
      have hn := (Set.ncard_le_ncard hsub hfinite).trans hroot
      have hW : W.card ≤ 25 := hW
      have hn' : USet.ncard ≤ 25 * 64 ^ (N + k) := by
        exact hn.trans (Nat.mul_le_mul_right _ hW)
      exact_mod_cast hn'
    have hUfinite (U : UType) : Fintype (HmsosGoodCaseAssignments U.1) :=
      Fintype.ofFinite _
    have hsumU : ∀ U : UType,
        (∑' F : HmsosGoodCaseAssignments U.1,
          hmsosGoodCaseAssignmentOccurrenceMass φ β F.1) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
            Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
      intro U
      letI := hUfinite U
      have hAsum := ennreal_tsum_le_card_mul
        (fun F : HmsosGoodCaseAssignments U.1 =>
          hmsosGoodCaseAssignmentOccurrenceMass φ β F.1)
        (ENNReal.ofReal (Real.exp (-β / 2 * U.1.card))) ?_
      · have hAcountBase : Nat.card (HmsosGoodCaseAssignments U.1) ≤
            3 ^ U.1.card := by
          simpa [HmsosGoodCaseAssignments] using hmsosGoodCase_assignmentCount U.1
        have hAcount : Fintype.card (HmsosGoodCaseAssignments U.1) ≤ 3 ^ (N + k) := by
          rw [← Nat.card_eq_fintype_card]
          simpa [U.2.1.1] using hAcountBase
        have hAcast : (Fintype.card (HmsosGoodCaseAssignments U.1) : ENNReal) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (N + k)) := by
          exact_mod_cast hAcount
        have hrealCard : (U.1.card : ℝ) = (N + k : ℕ) := by
          exact_mod_cast U.2.1.1
        rw [hrealCard] at hAsum
        calc
          _ ≤ (Fintype.card (HmsosGoodCaseAssignments U.1) : ENNReal) *
              ENNReal.ofReal (Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := hAsum
          _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (N + k)) *
              ENNReal.ofReal (Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hAcast bot_le
          _ = ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
              exact (ENNReal.ofReal_mul
                (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (N + k))).symm
      · intro F
        let hF := F.2
        have hsub (a : Fin 2) (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : D ∈ F.1 a) :
            D ⊆ U.1 := by
          intro v hv
          have hvUnion : v ∈ (F.1 0).biUnion id ∪ (F.1 1).biUnion id := by
            fin_cases a
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨D, hD, hv⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨D, hD, hv⟩))
          have hvU : v ∈ U.1 := by
            rw [hF.2.2]
            exact hvUnion
          exact hvU
        have hprob := hassign β hβassign n Θ₁ Θ₂ φ U.1 F.1
          hF.1 hF.2.1 hsub hF.2.2 U.2.2.1
        exact hprob
    have hsumUtotal := ennreal_tsum_le_card_mul
      (fun U : UType => ∑' F : HmsosGoodCaseAssignments U.1,
        hmsosGoodCaseAssignmentOccurrenceMass φ β F.1)
      (ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
        Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)))) hsumU
    have hUcast : (Fintype.card UType : ENNReal) ≤
        ENNReal.ofReal (25 * (64 : ℝ) ^ (N + k)) := by
      exact_mod_cast hUcount
    calc
      _ ≤ (Fintype.card UType : ENNReal) *
            ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := hsumUtotal
      _ ≤ ENNReal.ofReal (25 * (64 : ℝ) ^ (N + k)) *
            ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hUcast bot_le
      _ = ENNReal.ofReal ((25 : ℝ) * (64 : ℝ) ^ (N + k)) *
            ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (25 * (192 : ℝ) ^ (N + k) *
            Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (64 : ℝ) ^ (N + k) * (3 : ℝ) ^ (N + k) =
              (192 : ℝ) ^ (N + k) := by
            rw [← mul_pow]
            norm_num
          calc
            25 * (64 : ℝ) ^ (N + k) *
                ((3 : ℝ) ^ (N + k) * Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) =
                25 * ((64 : ℝ) ^ (N + k) * (3 : ℝ) ^ (N + k)) *
                  Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)) := by ring
            _ = 25 * (192 : ℝ) ^ (N + k) *
                  Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)) := by rw [hpow]
  unfold hmsosGoodCaseThinRootedMass
  dsimp
  exact (ENNReal.tsum_le_tsum hterm).trans hGeom

/-- The twenty-five candidate transverse roots assigned to one reference triangle by its
unique reference face (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). Taking the quotient image keeps
the definition valid when the radius-two block wraps around the torus. -/
noncomputable def hmsosGoodCaseReferenceRootSquares {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Finset (TransverseTorus n Θ₁ Θ₂) :=
  footprintOffsets.image fun t =>
    QuotientAddGroup.mk
      (squareOfCube
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) x)).1.1 + t)

/-- The root block has at most twenty-five quotient squares, including on a small torus where
distinct offsets may be identified. -/
theorem hmsosGoodCaseReferenceRootSquares_card_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    (hmsosGoodCaseReferenceRootSquares φ x).card ≤ 25 := by
  calc
    _ ≤ footprintOffsets.card := Finset.card_image_le
    _ = 25 := footprintOffsets_card

/-- Sum the full-gas thin-component mass over the reference triangles in a finite window. -/
noncomputable def hmsosGoodCaseWindowRootMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) : ENNReal :=
  ∑' x : {x // x ∈ A},
    hmsosGoodCaseThinRootedMass φ β B r (hmsosGoodCaseReferenceRootSquares φ x.1)

/-- Per-root mass estimate used to prove `prop:hmsos-conditional-locality#good-case`.

The complete periodic two-copy support gas is used throughout. For each reference triangle in
`A`, the root block is the quotient image of its 5×5 footprint block; the nested mass sums over
all union sizes `m ≥ ⌈r/(10 Bβ)⌉`, all thin connected unions reaching diameter `r/2`, and their
three-color two-copy assignments. Thus this is the finite-window union bound in the source proof
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).

This is an intermediate union-bound majorant, not the source node declaration.

Statement

```lean
theorem hmsosConditionalLocality_goodCaseRootMassBound :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℝ),
        hmsosGoodCaseWindowRootMass φ β (historyBudget β) r A ≤
          ENNReal.ofReal
            ((A.card : ℝ) * 50 *
              Real.exp (-β * r / (40 * historyBudget β)))
```

* Large `β`: the leading existential threshold `β₀`.
* Each reference window: `A : HmsosReferenceWindow ...` after the torus and reference.
* Each root `x ∈ A`: the subtype index in `hmsosGoodCaseWindowRootMass`.
* The sum over union sizes `m ≥ c r/B_β`: the `k : ℕ` tsum in `hmsosGoodCaseThinRootedMass`, with
  `m = ⌈r/(10 Bβ)⌉ + k`; the diameter and thinness hypotheses are fields of its support subtype.
* At most `3^m` assignments of the squares of a union to copy one, copy two or both:
  `HmsosGoodCaseAssignments` and `hmsosGoodCase_assignmentCount`.
* At most `25·64^m` choices of the union at a root: `hmsosGoodCase_rootedSupportCount` and
  `hmsosGoodCaseReferenceRootSquares_card_le`.
* The bound `e^{-βm/2}` on the probability of each assignment in the two copies: the
  fixed-assignment deletion estimate `hmsosConditionalLocality_goodCaseAssignmentProbability`.
* The geometric tail and the union bound over `x ∈ A`: the conclusion, with explicit constants
  `50` and `1/40`.
-/
theorem hmsosConditionalLocality_goodCaseRootMassBound :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℝ),
        hmsosGoodCaseWindowRootMass φ β (historyBudget β) r A ≤
          ENNReal.ofReal
            ((A.card : ℝ) * 50 *
              Real.exp (-β * r / (40 * historyBudget β))) := by
  obtain ⟨βroot, hroot⟩ := hmsosConditionalLocality_goodCaseRootMass
  refine ⟨βroot, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ A r
  letI : Fintype (↥A) := Fintype.ofFinite _
  have hterm : ∀ x : ↥A,
      hmsosGoodCaseThinRootedMass φ β (historyBudget β) r
          (hmsosGoodCaseReferenceRootSquares φ x.1) ≤
        ENNReal.ofReal (50 *
          Real.exp (-β * r / (40 * historyBudget β))) := by
    intro x
    exact hroot β hβ n Θ₁ Θ₂ φ
      (hmsosGoodCaseReferenceRootSquares φ x.1) r
      (hmsosGoodCaseReferenceRootSquares_card_le φ x.1)
  have hsum := ennreal_tsum_le_card_mul
    (fun x : ↥A => hmsosGoodCaseThinRootedMass φ β (historyBudget β) r
      (hmsosGoodCaseReferenceRootSquares φ x.1))
    (ENNReal.ofReal (50 * Real.exp (-β * r / (40 * historyBudget β)))) hterm
  have hcard : (Fintype.card ↥A : ENNReal) = ENNReal.ofReal (A.card : ℝ) := by
    simp
  unfold hmsosGoodCaseWindowRootMass
  calc
    _ ≤ (Fintype.card ↥A : ENNReal) *
        ENNReal.ofReal (50 * Real.exp (-β * r / (40 * historyBudget β))) := hsum
    _ = ENNReal.ofReal ((A.card : ℝ) * 50 *
        Real.exp (-β * r / (40 * historyBudget β))) := by
      rw [hcard]
      rw [← ENNReal.ofReal_mul
        (by positivity : (0 : ℝ) ≤ (A.card : ℝ))]
      congr 1
      ring

/-- Candidate thin components in the complete two-copy gas, indexed by their union size,
union support, and copy assignment. -/
abbrev HmsosGoodCaseRootedCandidates {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B r : ℝ)
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) :=
  Σ k : ℕ,
    Σ U : HmsosGoodCaseThinRootedSupport φ B r W
      (⌈r / (10 * B)⌉₊ + k),
      HmsosGoodCaseAssignments U.1

/-- Candidate thin components rooted at a reference triangle of the window. -/
abbrev HmsosGoodCaseWindowCandidates {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :=
  Σ x : {x // x ∈ A},
    HmsosGoodCaseRootedCandidates φ B r
      (hmsosGoodCaseReferenceRootSquares φ x.1)

/-- A support assignment occurs when all of its supports are present in the complete two-copy
marked hard-core gas. -/
def hmsosGoodCaseCandidateOccurs {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (c : HmsosGoodCaseWindowCandidates φ B r A)
    (G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂)) : Prop :=
  hmsosGoodCaseMarkedAssignment c.2.2.2.1 ⊆ G.1

/-- The thin exceptional event is the union over all rooted support assignments that occur in
the two independent complete periodic copies. -/
def hmsosGoodCaseWindowEvent {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    Set (MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂)) :=
  ⋃ c : HmsosGoodCaseWindowCandidates φ B r A,
    {G | hmsosGoodCaseCandidateOccurs φ B r A c G}

/-- Probability of the thin exceptional event under the complete periodic two-copy gas. -/
noncomputable def hmsosGoodCaseWindowEventProbability {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) : ENNReal :=
  ∑' G : {G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) //
      G ∈ hmsosGoodCaseWindowEvent φ B r A},
    hmsosGoodCaseMarkedGasPMF φ β G.1

/-- The union bound over thin assignments is dominated by the per-root occurrence-mass sum.
Each occurrence mass uses the normalized complete periodic marked gas in both copies. -/
theorem hmsosGoodCaseWindowEventProbability_le_rootMass
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosGoodCaseWindowEventProbability φ β B r A ≤
      hmsosGoodCaseWindowRootMass φ β B r A := by
  classical
  unfold hmsosGoodCaseWindowEventProbability hmsosGoodCaseWindowEvent
  calc
    _ ≤ ∑' c : HmsosGoodCaseWindowCandidates φ B r A,
        ∑' G : {G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) //
            hmsosGoodCaseCandidateOccurs φ B r A c G},
          hmsosGoodCaseMarkedGasPMF φ β G.1 :=
      ENNReal.tsum_iUnion_le_tsum _ _
    _ = hmsosGoodCaseWindowRootMass φ β B r A := by
      simp only [hmsosGoodCaseWindowRootMass, hmsosGoodCaseThinRootedMass,
        HmsosGoodCaseWindowCandidates, HmsosGoodCaseRootedCandidates,
        hmsosGoodCaseCandidateOccurs, hmsosGoodCaseAssignmentOccurrenceMass,
        ENNReal.tsum_sigma']

/-- Surrogate bound on rooted thin support assignments in two independent copies of the
complete periodic support gas. The source-facing marked-component event is bounded in
`ConditionalLocalityMixedUnionBound.lean` (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).

Statement

```lean
theorem hmsosConditionalLocality_goodCaseSurrogate :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℝ),
        hmsosGoodCaseWindowEventProbability φ β (historyBudget β) r A ≤
          ENNReal.ofReal
            ((A.card : ℝ) * 50 *
              Real.exp (-β * r / (40 * historyBudget β)))
```

* Large `β`: the leading existential threshold `β₀`.
* The two independent copies of the complete periodic support gas: `hmsosGoodCaseMarkedGasPMF`,
  the hard-core PMF on two independently tagged support families with the full isolated activity
  per support.
* A thin union component: the event that some connected rooted union support of diameter at least
  `r/2`, thin footprint, and a compatible two-copy assignment occurs.
* Each root `x ∈ A`: the event candidate's first sigma coordinate ranges over the subtype of `A`;
  its root square set has at most 25 elements.
* At most `3^m` assignments and at most `25·64^m` rooted unions: the candidate enumeration,
  `hmsosGoodCase_assignmentCount`, and `hmsosGoodCase_rootedSupportCount`.
* The bound `e^{-βm/2}` for each assignment:
  `hmsosConditionalLocality_goodCaseAssignmentProbability`, proved by marked-gas deletion.
* The geometric tail and the union bound: `hmsosGoodCaseWindowEventProbability_le_rootMass` and
  `hmsosConditionalLocality_goodCaseRootMassBound`, with constants `50` and `1/40`.
-/
theorem hmsosConditionalLocality_goodCaseSurrogate :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℝ),
        hmsosGoodCaseWindowEventProbability φ β (historyBudget β) r A ≤
          ENNReal.ofReal
            ((A.card : ℝ) * 50 *
              Real.exp (-β * r / (40 * historyBudget β))) := by
  obtain ⟨β₀, hroot⟩ := hmsosConditionalLocality_goodCaseRootMassBound
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ A r
  exact (hmsosGoodCaseWindowEventProbability_le_rootMass φ β
      (historyBudget β) r A).trans (hroot β hβ n Θ₁ Θ₂ φ A r)

end
end TiltedIsing.Impl.Hmsos

end

/-!
## Auxiliary statement — support-assignment deletion estimate

This is a helper for `prop:hmsos-conditional-locality#good-case`, not its source-node
declaration. It is intentionally recorded separately because its law is the aggregate support
gas and the source step still needs the radius-truncated state-law pushforward and the union-bound
conclusion.

```lean
theorem hmsosConditionalLocality_goodCaseAssignmentProbability :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (U : Finset (TransverseTorus n Θ₁ Θ₂))
        (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
        (∀ a D, D ∈ F a → PeriodicSupportConnected D) →
        (∀ a, @QuotientActualSupportsCompatible
          (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) →
        (∀ a D, D ∈ F a → D ⊆ U) →
        U = (F 0).biUnion id ∪ (F 1).biUnion id →
        ((periodicFootprintPattern φ U).card : ℝ) < historyBudget β * U.card →
        (∑' G : {G : MarkedGasFamily (@hmsosGoodCaseCompatible n Θ₁ Θ₂) //
            hmsosGoodCaseMarkedAssignment F ⊆ G.1},
          hmsosGoodCaseMarkedGasPMF φ β G.1) ≤
          ENNReal.ofReal (Real.exp (-β / 2 * U.card))
```

* Large inverse temperature: `β₀` is the maximum of the activity threshold and the
  thin-support product threshold.
* Torus, reference, union support, and two-copy supports: `n`, `Θ₁`, `Θ₂`, `φ`, `U`, and `F`.
* Defect and separation conditions: the connectedness and per-copy compatibility premises.
* Union, thinness, and support containment: the last three premises, with the exact physical
  footprint cardinality in the thinness clause.
* Assignment probability and its exponential activity bound: the conclusion, from the generic
  deletion theorem and the activity-product estimate.

The declaration is compiled and has no axioms beyond `propext`, `Classical.choice`, and
`Quot.sound`. It is not the `#good-case` node because `hmsosGoodCaseMarkedGasPMF` is currently the
aggregate support gas; no equality to the kernel carrier's actual radius-truncated state law has
been proved here.
-/
