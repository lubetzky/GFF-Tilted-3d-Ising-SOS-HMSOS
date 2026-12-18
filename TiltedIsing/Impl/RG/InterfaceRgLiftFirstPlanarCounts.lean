-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarEnvelopes
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarWitness
import TiltedIsing.Impl.Sos.PlanarHistoryFiniteFamilyRealization

/-! # Rooted counts of intrinsic planar interface fat patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

private theorem finite_planar_projection_injective (F : Finset RGPlanarPattern) :
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      Set.InjOn (fun P => periodicTilePattern n n n
        ((hmsosRgPlanarEdges P).image (projectPeriodicTile n n n))) (F : Set RGPlanarPattern) := by
  let A := F.biUnion hmsosRgPlanarEdges
  obtain ⟨r, hr, hbound⟩ := planarHistory_finite_centroid_bound A
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * r)
  refine ⟨N, fun n hn P hP Q hQ he => ?_⟩
  have hs : 6 * r < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hPsub : hmsosRgPlanarEdges P ⊆ A := fun e he =>
    Finset.mem_biUnion.mpr ⟨P, hP, he⟩
  have hQsub : hmsosRgPlanarEdges Q ⊆ A := fun e he =>
    Finset.mem_biUnion.mpr ⟨Q, hQ, he⟩
  have hblack (R : RGPlanarPattern) :
      PeriodicBlackAnchored ((hmsosRgPlanarEdges R).image (projectPeriodicTile n n n)) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact projectPeriodicTile_black n n n a (R.1.property.1 a ((hmsosRgPlanarEdges_coe R) ▸ ha))
  have hi : Set.InjOn (projectPeriodicTile n n n) (A : Set _) := by
    intro e he f hf h
    obtain ⟨R, _, hR⟩ := Finset.mem_biUnion.mp he
    obtain ⟨S, _, hS⟩ := Finset.mem_biUnion.mp hf
    have hb (R : RGPlanarPattern) (e) (he : e ∈ hmsosRgPlanarEdges R) : e.1.2 = true :=
      R.blackFirst e ((hmsosRgPlanarEdges_coe R) ▸ he)
    have hEdge (R : RGPlanarPattern) (e) (he : e ∈ hmsosRgPlanarEdges R) : honeycomb.Adj e.1 e.2 :=
      R.1.property.1 e ((hmsosRgPlanarEdges_coe R) ▸ he)
    have hfirst : e.1 = f.1 := by
      apply quotientHex_injOn_centerBall 0 r hs (hbound e he).1 (hbound f hf).1
      simpa only [projectPeriodicTile, hb R e hR, hb S f hS, ite_true] using congrArg Prod.fst h
    have hi : edgeOrientation e.1 e.2 = edgeOrientation f.1 f.2 := congrArg Prod.snd h
    exact Prod.ext hfirst ((lozengeNeighbor_edgeOrientation (hEdge R e hR)).symm.trans
      ((congrArg₂ lozengeNeighbor hfirst hi).trans (lozengeNeighbor_edgeOrientation (hEdge S f hS))))
  have htiles := periodicTilePattern_injective_black (hblack P) (hblack Q) he
  have hsame : hmsosRgPlanarEdges P = hmsosRgPlanarEdges Q :=
    (Finset.image_injOn_powerset_of_injOn hi) (Finset.mem_powerset.mpr hPsub)
      (Finset.mem_powerset.mpr hQsub) htiles
  apply Subtype.ext
  apply Subtype.ext
  rw [← hmsosRgPlanarEdges_coe, ← hmsosRgPlanarEdges_coe, hsame]

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- For any fixed root and tile count, the entire planar fat family has
-- at most exp(rate × size) elements. A common arbitrarily large torus
-- embeds each finite subfamily before the rooted count is applied.
theorem interfaceRgPlanarFatEnvelopeLiftFirst_rootedCount {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ root m,
        let F := rgPlanarRootedPatterns root m (fun P =>
          interfaceRgPlanarEnvelopeLiftFirst U false β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P ≠ 0)
        F.Finite ∧ (F.ncard : ℝ) ≤ Real.exp (e β * (m : ℝ)) := by
  obtain ⟨C, c, _, hc, he, hcount⟩ := interfaceSixClassFamily_uniformEntropy U
  let e := markedWitnessUniformRate C c (interfaceWitnessConstantOf U)
  refine ⟨e, he, ?_⟩
  filter_upwards [hcount, interfaceRgPlanarFatEnvelopeLiftFirst_periodicWitness U,
    eventually_gt_atTop (0 : ℝ)] with β hcount hw hβ
  intro root m F
  have finiteCount (G : Finset RGPlanarPattern) (hG : (G : Set _) ⊆ F) :
      (G.card : ℝ) ≤ Real.exp (e β * (m : ℝ)) := by
    by_cases hn : G.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    have facts (P : ↥G) := hw P.val (hG P.property).2.1
    let bound : ↥G → ℕ := fun P => (facts P).choose
    obtain ⟨N₀, hN₀⟩ := finite_planar_projection_injective G
    let N₁ := Finset.univ.sup bound
    let N₂ := ⌈3 * historyRadius β / c⌉₊
    let n : ℕ+ := ⟨max N₀ (max N₁ N₂) + 1, by omega⟩
    have hn₀ : N₀ ≤ (n : ℕ) := (le_max_left _ _).trans (Nat.le_succ _)
    have hn₁ (P : ↥G) : bound P ≤ (n : ℕ) :=
      (Finset.le_sup (Finset.mem_univ P)).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (Nat.le_succ _)))
    have hn₂ : N₂ ≤ (n : ℕ) := (le_max_right _ _).trans
      ((le_max_right _ _).trans (Nat.le_succ _))
    have hr : historyRadius β ≤ c * flatTorusSystole n n n := by
      have hq : 3 * historyRadius β / c ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn₂)
      have hs := mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third n n n) hc.le
      linarith [(div_le_iff₀ hc).mp hq]
    let W (P : RGPlanarPattern) := periodicTilePattern n n n
      ((hmsosRgPlanarEdges P).image (projectPeriodicTile n n n))
    let X := rootedInterfaceWitnesses (interfaceWitnessConstantOf U) β n n n m
      (quotientHex (diagonalLattice n n n) root)
    let f (P : ↥G) : X :=
      let h := (facts P).choose_spec n (hn₁ P)
      ⟨W P.val, h.1, h.2.1.trans (hG P.property).1,
        h.2.2 root (hG P.property).2.2⟩
    obtain ⟨P, hP⟩ := hn
    have hm : interfaceHistoryBudget β ≤ (m : ℝ) := by
      have hp := (f ⟨P, hP⟩).property
      simpa only [hp.2.1] using hp.1.1
    let m' : ℕ+ := ⟨m, by
      have hpos := (interfaceHistoryBudget_pos hβ).trans_le hm
      exact_mod_cast hpos⟩
    obtain ⟨hf, hbound⟩ := hcount n n n m' (quotientHex (diagonalLattice n n n) root) hr hm
    letI : Finite X := hf
    have hi : Function.Injective f := fun P Q h =>
      Subtype.ext (hN₀ n hn₀ P.property Q.property (congrArg Subtype.val h))
    have hcard : G.card ≤ Nat.card X := by
      simpa using Nat.card_le_card_of_injective f hi
    change (Nat.card X : ℝ) ≤ Real.exp (e β * (m : ℝ)) at hbound
    exact (Nat.cast_le.mpr hcard).trans hbound
  have hfin : F.Finite := by
    by_contra hinf
    obtain ⟨G, hG, hc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈Real.exp (e β * (m : ℝ))⌉₊ + 1)
    have h := finiteCount G hG
    rw [hc, Nat.cast_add, Nat.cast_one] at h
    linarith [Nat.le_ceil (Real.exp (e β * (m : ℝ)))]
  exact ⟨hfin, by
    simpa only [Set.ncard_eq_toFinset_card _ hfin] using finiteCount hfin.toFinset
      (fun P hP => hfin.mem_toFinset.mp hP)⟩

end
end TiltedIsing.Impl.RG
