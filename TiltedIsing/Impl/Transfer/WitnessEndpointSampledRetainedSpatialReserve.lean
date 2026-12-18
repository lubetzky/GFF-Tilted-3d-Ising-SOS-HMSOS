-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterChart
import TiltedIsing.Impl.Transfer.WitnessEndpointRootClusterMass
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedPhysicalWords
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedChartMass
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputMass
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Spatial reserve in the signed sampled BBF output -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A marked retained word in outgoing engineering units with the incoming
spatial weight. -/
@[expose] noncomputable def witnessEndpointSampledRetainedPreSpatialWeight
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s : ℝ) (anchor : Q[Γ])
    (n : ℕ) (row : Fin n → JetLeg × Q[Γ]) : ℝ :=
  ((s / 2) ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun i => (row i).2)) *
    ‖((ρ * Real.sqrt (s / 2) : ℝ) : ℂ) ^ n * ∏ i, ((s / 2 : ℝ) : ℂ) ^ (row i).1.2.order‖

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A retained rooted contraction keeps the
incoming scale in its spatial weight and uses the outgoing scale
in its field and derivative units. -/
theorem witnessEndpoint_sampledRootClusterColourWordMass_preSpatial_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (t : ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖Ku i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
          ‖Ku root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    let good (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1)
    let C (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) (fun i => y (Fin.castAdd n i))
    let out (y : Fin (q + q + n) → JetLeg × Q[Γ]) (i : Fin n) :=
      y (Fin.natAdd (q + q) i)
    let ext (u : ℝ) (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (((ρ * Real.sqrt u : ℝ) : ℂ) ^ n) * ∏ i, (u : ℂ) ^ (out y i).1.2.order
    let t' := t / (Real.sqrt 2 : ℝ)
    let G := ‖((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q * t' ^ n‖
    (∑ y ∈ Finset.univ.filter good,
      (((s / 2) ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
        (Fin.cons anchor (fun i => (out y i).2))) *
      ‖((r + 1).factorial : ℂ)⁻¹ *
        (ext (s / 2) y *
          (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y))) *
          t ^ n‖) ≤
      (4 * G) * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r)) := by
  intro J hline hJ hA hB Ku W hrelative hmarked good C out ext t' G
  have ht (x : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      J (l.1, l.2 + x) (m.1, m.2 + x) = J l m := by
    simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hKu (i : Fin (r + 1)) (hi : i ≠ root)
      (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Q[Γ]) (u : Q[Γ]) :
      ‖Ku i α (fun j => x j + u)‖ = ‖Ku i α x‖ := by
    simp only [Ku, witnessEndpointRescaledVacuumRow, norm_mul, hK i hi]
  let V (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x)
  let M := jetKernelOneStepCompleteMajorant a J Ku 1 V
  have hbound := witnessEndpoint_quotientRootClusterMajorant_le
    Γ a J ht κ s Λ hκ hs hΛ hline root pivot anchor Ku hKu N hrelative hmarked
  have hM (y : Fin (q + q + n) → JetLeg × Q[Γ]) : 0 ≤ M y := by
    unfold M jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le)
        (norm_nonneg _)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ y ∈ Finset.univ.filter good, (4 * G) * M y := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp hy).2
      let z (i : Fin (q + q)) := y (Fin.castAdd n i)
      let Cu := jetKernelOneStepCovariance J z
      have heq := witnessEndpoint_sampledRetainedWord_eq_rescaled Γ τ g ρ s cGram
        hρ hs hcGram a heven K y hb hw
      let physical := jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y)
      let unit := jetKernelOneStepInputProduct a Ku y
      let fac := ((r + 1).factorial : ℂ)⁻¹
      let c := ((cGram : ℂ) / (ρ : ℂ)^2)^q
      change ext s y * physical = c * (unit * renormalizedVertexCumulant a Cu) at heq
      have hsp : ((s / 2) ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
          (Fin.cons anchor (fun i => (out y i).2)) =
          4 * V (fun i => (out y i).1) (fun i => (out y i).2) := by
        dsimp only [V]
        have hscale : ((s / 2) ^ 2)⁻¹ = 4 * (s ^ 2)⁻¹ := by
          field_simp [hs.ne']
          norm_num
        rw [hscale, mul_assoc]
      have hforest := jetKernelOneStep_cumulant_le_majorant a heven Cu
        (fun i => A (z (Fin.castAdd q i))) (fun i => B (z (Fin.natAdd q i))) 1
        zero_le_one (fun i j => hJ _ _) (fun i => hA _) (fun i => hB _)
      have hcoeff : ‖fac * (ext (s / 2) y * physical) * t ^ n‖ ≤
          G * (‖unit‖ * jetKernelOneStepWickMajorant a Cu 1) := by
        calc
          _ ≤ ‖fac * (ext s y * physical) * t' ^ n‖ := by
            let k := ∑ i, (out y i).1.2.order
            have he (u : ℝ) (v : ℂ) :
                fac * (ext u y * physical) * v ^ n =
                  (((ρ * Real.sqrt u : ℝ) : ℂ) ^ n) * (u : ℂ) ^ k *
                    (physical * fac) * v ^ n := by
              dsimp only [ext, k]
              rw [Finset.prod_pow_eq_pow_sum]
              ring
            rw [he (s / 2) t, he s t']
            exact sampledRetainedHalfEngineering_le ρ s hρ hs n
              (∑ i, (out y i).1.2.order) (physical * fac) t
          _ = G * (‖unit‖ * ‖renormalizedVertexCumulant a Cu‖) := by
            rw [heq]
            rw [show fac * (c * (unit * renormalizedVertexCumulant a Cu)) * t' ^ n =
              (fac * c * t' ^ n) * (unit * renormalizedVertexCumulant a Cu) by ring, norm_mul,
              norm_mul unit (renormalizedVertexCumulant a Cu)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hforest (norm_nonneg _))
            (norm_nonneg _)
      change _ ≤ (4 * G) * ((V (fun i => (out y i).1) (fun i => (out y i).2) * ‖unit‖) *
        jetKernelOneStepWickMajorant a Cu 1)
      rw [hsp]
      refine (mul_le_mul_of_nonneg_left hcoeff
        (by dsimp [V, finiteVolumeJetBBFPositionWeight]; positivity)).trans_eq ?_
      ring
    _ ≤ ∑ y, (4 * G) * M y := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun y _ _ => mul_nonneg (by dsimp [G]; positivity) (hM y))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hbound (by dsimp [G]; positivity)

set_option backward.isDefEq.respectTransparency false in
/-- The retained colour-sector bound in the incoming spatial weight
and outgoing engineering units. -/
private theorem witnessEndpoint_sampledRootClusterSectorMass_preSpatial_le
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
    let W := witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor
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
    unfold W witnessEndpointSampledRetainedPreSpatialWeight
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hflat := witnessEndpoint_sampledRetainedSectorMass_le_flat Γ τ g site
    f e S b c mark root t W hW he hb htwo hcap
  have hmass := witnessEndpoint_sampledRootClusterColourWordMass_preSpatial_le Γ τ g κ ρ s cGram Λ
    hκ hρ hs hc hΛ t a (fun i => (hlen i).symm ▸ he i) root pivot anchor K hrel N A B
    hline hJ hA hB hordinary hmarked
  refine hflat.trans ((le_of_eq ?_).trans hmass)
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [W, witnessEndpointSampledRetainedPreSpatialWeight]
  simp only [norm_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Count the signed retained rows in the stronger spatial weight,
including the one-vertex selection. -/
private theorem witnessEndpoint_sampledRootClusterCountedMass_preSpatial_le_of_spatialBounds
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
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor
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
  · have hphysical := witnessEndpoint_sampledRootClusterSectorMass_preSpatial_le Γ τ g site f e S b.val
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

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. In every order of the sampled chart, including
contractions at the marked vertex alone, the output retains the input
spatial weight. The engineering units are those of the next scale.
The ordinary chart supplies all unmarked vertex budgets. -/
theorem witnessEndpoint_sampledRootClusterCountedMass_preSpatial_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (U : FiniteVolumeJetChart Γ) (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z
    ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖) ≤
      ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ ‖t / (Real.sqrt 2 : ℝ)‖ (Real.sqrt cGram / ρ)) *
      ((r + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal M * (ENNReal.ofReal ‖U‖) ^ r) := by
  intro J hline hJ hA hB c idx C W M
  let N (root i : Fin (r + 1)) (j : Fin (2 * d)) (b : Fin (j.val + 2) → Bool) :=
    if i = root then witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor ⟨j, b⟩
    else finiteVolumeJetChartColorMass Γ U j.val b
  have hmark (z : WitnessEndpointSampledWordColour d) :
      0 ≤ witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z := by
    unfold witnessEndpointSampledRootClusterColourMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hord (j : Fin (2 * d)) (b : Fin (j.val + 2) → Bool) :
      0 ≤ finiteVolumeJetChartColorMass Γ U j.val b := by
    unfold finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ite_nonneg (norm_nonneg _) le_rfl
  have hN root i j b : 0 ≤ N root i j b := ite_nonneg (hmark _) (hord _ _)
  have h := witnessEndpoint_sampledRootClusterCountedMass_preSpatial_le_of_spatialBounds Γ τ g site
    c mark κ ρ s cGram Λ hκ hρ hs hc hΛ t hreserve anchor N hN A B (n := n) ?_
  · refine h.trans ?_
    rw [mul_assoc (ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ ‖t / (Real.sqrt 2 : ℝ)‖ (Real.sqrt cGram / ρ))) ((r + 1 : ℕ) : ℝ≥0∞)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    have hM (root : Fin (r + 1)) :
        (∑ j, ∑ b, ENNReal.ofReal (N root root j b)) = ENNReal.ofReal M := by
      unfold M N
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => hmark _)]
      simp only [ite_true, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hmark _)]
    have hOrd (root i : Fin (r + 1)) (hi : i ≠ root) :
        (∑ j, ∑ b, ENNReal.ofReal (N root i j b)) ≤ ENNReal.ofReal ‖U‖ := by
      have hOrd := ENNReal.ofReal_le_ofReal (witnessEndpoint_sampledOrdinaryColourMass_total_le Γ U d)
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => hord _ _)] at hOrd
      simpa only [N, ite_eq_right hi, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hord _ _)] using hOrd
    have hroot (root : Fin (r + 1)) :
        (∏ i, ∑ j, ∑ b, ENNReal.ofReal (N root i j b)) ≤
          ENNReal.ofReal M * (ENNReal.ofReal ‖U‖) ^ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), hM]
      apply mul_le_mul_of_nonneg_left _ zero_le
      calc
        _ ≤ ∏ _ ∈ Finset.univ.erase root, ENNReal.ofReal ‖U‖ :=
          Finset.prod_le_prod fun i hi => hOrd root i (Finset.ne_of_mem_erase hi)
        _ = _ := by simp
    exact (Finset.sum_le_sum fun root _ => hroot root).trans_eq (by simp [nsmul_eq_mul])
  · intro root f e S b f' slot role hb σ a hlen pivot K
    refine ⟨hline, hJ, hA, hB, ?_, ?_, ?_⟩
    · intro i hi α x u
      have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs U
        (f i) (hlen i) (b.val i) (b.property.2.2 i)).1 α x u
      simpa only [K, c, ite_eq_right hi] using congrArg norm h
    · intro i hi
      have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs U
        (f i) (hlen i) (b.val i) (b.property.2.2 i)).2
      simpa only [K, c, pivot, N, ite_eq_right hi] using h.le
    · have h := sampledRootClusterColourMass_transport Γ mark κ ρ s anchor
        ⟨f root, b.val root⟩ (hlen root)
      simpa only [K, N, ite_true] using h.le

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed retained series in the actual
sampled chart retains the spatial weight of the input chart,
including all one-vertex and positive ordinary branching orders.
Only the degree and derivative units are rescaled. -/
theorem witnessEndpoint_sampledRootClusterSeries_preSpatial_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (U : FiniteVolumeJetChart Γ) (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z
    let x := Λ * ‖U‖ / 2
    x < 1 →
    (∑' r : ℕ, ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖)) ≤
      ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) ∧
    (∀ i : FiniteVolumeBBFSiteWordIndex Γ n, Summable (fun r : ℕ =>
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖)) ∧
    ENNReal.ofReal (∑ i, W i *
      ‖∑' r : ℕ, witnessEndpointSampledRetainedCoefficients Γ C idx idx
        (r := r) c mark t i‖) ≤ ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) := by
  intro J hline hJ hA hB c idx C W M x hx
  have hM : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro z _
    unfold witnessEndpointSampledRootClusterColourMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hx₀ : 0 ≤ x := by dsimp only [x]; positivity
  let F (r : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
    witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i
  let S (r : ℕ) := ENNReal.ofReal (∑ i, W i * ‖F r i‖)
  have horder (r : ℕ) := witnessEndpoint_sampledRootClusterCountedMass_preSpatial_le_of_chart Γ
    (r := r) τ hτ g site U mark κ ρ s cGram Λ hκ hρ hs hc hΛ t hreserve anchor A B
    (n := n) hline hJ hA hB
  have hzero : S 0 ≤ ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M) := by
    have h := horder 0
    simp only [witnessEndpointSampledOrderFactor, ite_true, Nat.zero_add, Nat.cast_one,
      one_mul, pow_zero, mul_one] at h
    exact h.trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)])
  have htail : (∑' r : ℕ, S (r + 1)) ≤ ENNReal.ofReal (2 * M * x / (1 - x)) := by
    calc
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (2 * M * x ^ (r + 1)) := by
        apply ENNReal.tsum_le_tsum
        intro r
        have h := horder (r + 1)
        simp only [witnessEndpointSampledOrderFactor, Nat.succ_ne_zero, ite_false] at h
        refine h.trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (norm_nonneg U),
          ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        let k := r + 1
        have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
        have hk₀ : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk
        change (4 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * Λ ^ k *
          (1 / 2 : ℝ) ^ (k + 1)) * (k + 1 : ℕ) * (M * ‖U‖ ^ k) ≤ 2 * M * x ^ k
        have heq : (4 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * Λ ^ k *
          (1 / 2 : ℝ) ^ (k + 1)) * (k + 1 : ℕ) * (M * ‖U‖ ^ k) =
            2 * M * x ^ k / k := by
          rw [pow_succ (1 / 2 : ℝ)]
          dsimp only [x]
          rw [show Λ * ‖U‖ / 2 = Λ * ‖U‖ * (1 / 2) by ring, mul_pow, mul_pow]
          field_simp [hk₀.ne', show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          ring
        rw [heq, div_le_iff₀ hk₀]
        exact le_mul_of_one_le_right (by positivity) hk
      _ = _ := by
        have hsum : Summable (fun r : ℕ => x ^ r) := summable_geometric_of_lt_one hx₀ hx
        have hsum' : Summable (fun r : ℕ => 2 * M * x ^ (r + 1)) := by
          simp only [pow_succ']
          exact (hsum.mul_left x).mul_left (2 * M)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum']
        apply congrArg ENNReal.ofReal
        simp only [pow_succ', ← mul_assoc, tsum_mul_left]
        rw [tsum_geometric_of_lt_one hx₀ hx, div_eq_mul_inv]
  have hseries : (∑' r : ℕ, S r) ≤ ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) := by
    rw [tsum_eq_zero_add' ENNReal.summable,
      ENNReal.ofReal_add (by positivity : 0 ≤ (4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M) (by positivity : 0 ≤ 2 * M * x / (1 - x))]
    exact add_le_add hzero htail
  have hW (i : FiniteVolumeBBFSiteWordIndex Γ n) : 0 < W i := by
    unfold W witnessEndpointSampledRetainedPreSpatialWeight
    refine mul_pos (mul_pos (inv_pos.mpr (pow_pos (half_pos hs) 2)) (Real.exp_pos _)) ?_
    rw [norm_mul, norm_prod]
    apply mul_pos
    · rw [norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ ρ * Real.sqrt (s / 2))]
      exact pow_pos (mul_pos hρ (Real.sqrt_pos.mpr (half_pos hs))) _
    · exact Finset.prod_pos fun _ _ => by
        rw [norm_pow, Complex.norm_of_nonneg (half_pos hs).le]
        exact pow_pos (half_pos hs) _
  have hsum := weightedSampledCoefficient_tsum_le F W hW
    (ne_of_lt (lt_of_le_of_lt hseries ENNReal.ofReal_lt_top))
  exact ⟨hseries, hsum.1, hsum.2.trans hseries⟩

end TiltedIsing.Impl.Transfer
