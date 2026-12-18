-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterWords
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedAllOrders
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Signed retained sectors in the common anchored diameter norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Gram and spatial input estimates with the insertion site included in the marked word. -/
@[expose] def WitnessEndpointRootClusterSectorSpatialBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram Λ : ℝ) {r q k : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) : Prop :=
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
    let V (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) ∧
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) ∧
    (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) ∧
    (∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖) ∧
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        V i y.val * ‖Ku i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) ∧
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
          ‖Ku root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root)

set_option backward.isDefEq.respectTransparency false in
/-- In each surviving retained sector the actual signed output rows obey
the anchored spatial estimate. The input norms are those of the rows
restricted to the sector's ordered colour mask (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRootClusterSectorMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m D : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (f : Fin (r + 1) → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1))
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (anchor : Q[Γ]) (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let f' (i : Fin (r + 1)) := (f i).val + 2
    let slot := (jetKernelOneStepInputEnum f').symm
    let chosen (i : Fin (r + 1)) : Finset (Fin (f' i)) := (S i).val
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2)
      ((Finset.univ.sigma chosen).map slot.symm.toEmbedding)ᶜ
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (he : ∀ i, Even (f' i)) (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = f' i := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pivot (i : Fin (r + 1)) := Fin.cast (hlen i).symm 0
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let U (i : Fin (r + 1)) (y : Fin (f' i) → JetLeg × Q[Γ]) :=
      if ∀ j, black (y j) = b i j then
        let u : FiniteVolumeBBFSiteWordIndex Γ d :=
          ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ (f i)).symm y⟩
        if i = root then mark u else c u
      else 0
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Q[Γ]) :=
      U i (fun j => (α (Fin.cast (hlen i).symm j), x (Fin.cast (hlen i).symm j)))
    WitnessEndpointRootClusterSectorSpatialBounds Γ τ g κ ρ s cGram Λ a root pivot anchor K N A B →
    ∀ (htwo : 2 ≤ k) (hcap : k ≤ 2 * D),
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W := witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
    let fac := ((r + 1).factorial : ℂ)⁻¹
    (‖fac‖ * ∑ y : {y : (i : Fin (r + 1)) → Fin (f' i) → JetLeg × Q[Γ] //
        (fun i j => black (y i j)) = b},
      (witnessEndpointSampledRetainedRow Γ C idx idx (n := D) c mark root t
        ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
          ⟨f, ⟨e, S⟩, y.val⟩)).elim 0 (fun (j, z) =>
          W (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) * ‖z‖)) ≤
      (4 * ‖fac * ((cGram : ℂ) / (ρ : ℂ)^2)^q * (t / (Real.sqrt 2 : ℝ)) ^ k‖) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
          Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
          ((∏ i, N i) * Λ ^ r)) := by
  intro f' slot chosen role k q he hb σ a hlen pivot black U K hspatial htwo hcap idx C W fac
  obtain ⟨hline, hJ, hA, hB, hrel, hordinary, hmarked⟩ := hspatial
  have hW (l : ℕ) (out : Fin l → JetLeg × Q[Γ]) : 0 ≤ W l out := by
    unfold W witnessEndpointSampledRetainedAnchorWeight
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hflat := witnessEndpoint_sampledRetainedSectorMass_le_flat Γ τ g site
    f e S b c mark root t W hW he hb htwo hcap
  have hmass := witnessEndpoint_sampledRootClusterColourWordMass_le Γ τ g κ ρ s cGram Λ
    hκ hρ hs hc hΛ t a (fun i => (hlen i).symm ▸ he i) root pivot anchor K hrel N A B
    hline hJ hA hB hordinary hmarked
  refine hflat.trans ((le_of_eq ?_).trans hmass)
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [W, witnessEndpointSampledRetainedAnchorWeight]
  simp only [norm_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Apply the selected tree and colour counts with the same anchored
input and output weight, including the one-vertex selection
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRootClusterCountedMass_le_of_spatialBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    (N : (root i : Fin (r + 1)) → (j : Fin (2 * d)) → (Fin (j.val + 2) → Bool) → ℝ)
    (hN : ∀ root i j b, 0 ≤ N root i j b)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    (∀ (root : Fin (r + 1)) (f : Fin (r + 1) → Fin (2 * d))
        (e : Fin (r + 1) → ℕ) (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
        (b : JetKernelOneStepColorFiber (fun i => (f i).val) e S),
      let f' (i : Fin (r + 1)) := (f i).val + 2
      let slot := (jetKernelOneStepInputEnum f').symm
      let role := firstTreeChoiceRole (fun j => b.val (slot j).1 (slot j).2)
        ((Finset.univ.sigma (fun i => (S i).val)).map slot.symm.toEmbedding)ᶜ
      ∀ hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
      let σ := firstTreeBalancedRoleEnum role hb
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
      let hlen (i : Fin (r + 1)) : (a.words i).length = f' i := by
        simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
          jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
      let pivot (i : Fin (r + 1)) := Fin.cast (hlen i).symm 0
      let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
          (x : Fin (a.words i).length → Q[Γ]) :=
        let y (j : Fin (f' i)) := (α (Fin.cast (hlen i).symm j), x (Fin.cast (hlen i).symm j))
        if ∀ j, decide ((y j).1.1.val % 2 = 0) = b.val i j then
          let u : FiniteVolumeBBFSiteWordIndex Γ d :=
            ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ (f i)).symm y⟩
          if i = root then mark u else c u
        else 0
      WitnessEndpointRootClusterSectorSpatialBounds Γ τ g κ ρ s cGram Λ a root pivot
        anchor K (fun i => N root i (f i) (b.val i)) A B) →
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (j : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
        (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2)
    ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖) ≤
      ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ ‖t / (Real.sqrt 2 : ℝ)‖ (Real.sqrt cGram / ρ)) *
      ∑ root, ∏ i, ∑ j, ∑ b, ENNReal.ofReal (N root i j b) := by
  intro hspatial idx C W
  have hW i : 0 ≤ W i :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  apply witnessEndpoint_sampledRetainedCoefficients_weightedMass_le_of_allSectorBounds
    Γ C idx c mark t W hW ‖t / (Real.sqrt 2 : ℝ)‖ (Real.sqrt cGram / ρ) Λ
      (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hρ.le) hΛ hreserve
  intro root f e S b
  let f' (i : Fin (r + 1)) := (f i).val + 2
  let slot := jetKernelOneStepInputEnum f'
  let R := firstTreeChoiceRole (fun j => b.val (slot.symm j).1 (slot.symm j).2)
    ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount R .external
  let q := firstTreeRoleCount R .fastBlack
  let Nc i := N root i (f i) (b.val i)
  have hNc i : 0 ≤ Nc i := hN _ _ _ _
  have hR : R = jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b.val i j)) :=
    witnessEndpoint_sampledRetainedRole_eq_canonical S b.val
  have hb : firstTreeRoleCount R .fastWhite = q := by simpa only [q, hR] using b.property.1
  have htwo : 2 ≤ k := by simpa only [k, hR] using b.property.2.1
  have hk : k = ∑ i, e.val i := by
    unfold k
    rw [hR, jetKernelOneStepInputRole_external_count]
  by_cases hcap : k ≤ 2 * n
  · have hphysical := witnessEndpoint_sampledRootClusterSectorMass_le Γ τ g site f e S b.val
      c mark root κ ρ s cGram Λ hκ hρ hs hc hΛ t anchor Nc A B b.property.2.2 hb
      (hspatial root f e.val S b hb) htwo hcap
    have hcapacity := witnessEndpoint_sampledRetainedCapacity_eq (by omega : 0 < r + 1)
      (fun i => (f i).val) e.val S b hb
    have hdegree : (∑ i, f' i) = q + q + k := by
      have hh := Fintype.card_congr (firstTreeBalancedRoleEnum R hb)
      simpa only [Fintype.card_fin, JetKernelOneStepInputSlots,
        Fintype.card_sigma, f'] using hh.symm
    have he (i : Fin (r + 1)) : e.val i ≤ f' i := by
      simpa only [(S i).property, Fintype.card_fin] using Finset.card_le_univ (S i).val
    have hfac := witnessEndpoint_sampledRetainedPrefactor_eq (fun i => (f i).val) e.val
      he hk hdegree cGram ρ hc.le hρ t
    refine (ENNReal.ofReal_le_ofReal hphysical).trans_eq ?_
    -- Replace the abstract family capacity by the sizes of its actual
    -- retained complements, then move the nonnegative row masses into ENNReal.
    let fam := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum R hb)
    let capacity (i : Fin (r + 1)) :=
      Nat.card {j : Fin q ⊕ Fin q // Sum.elim fam.blackVertex fam.whiteVertex j = i}
    change ENNReal.ofReal
      ((4 * ‖((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q *
        (t / (Real.sqrt 2 : ℝ)) ^ k‖) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ) *
          ((∏ i, Nc i) * Λ ^ r))) = _
    rw [show capacity = (fun i => (f i).val + 2 - e.val i) from funext hcapacity, hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hNc i), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have hz :
        (∑ y : {y : (i : Fin (r + 1)) → Fin (f' i) → JetLeg × Q[Γ] //
            (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b.val},
          (witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark root t
            ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
              ⟨f, ⟨e, S⟩, y.val⟩)).elim 0 (fun x => W x.1 * ‖x.2‖)) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply,
        witnessEndpoint_sampledRetainedRow_eq_none_of_degree_gt Γ C idx c mark root t f e.val S
          y.val (by omega)]
      rfl
    rw [hz, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

end TiltedIsing.Impl.Transfer
