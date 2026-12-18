-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumOccurrenceRows
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumFixedColourMass
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder
import Mathlib.Tactic

/-! # Counted complete vacuum colours on the physical quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The child mass uses an absolute origin for a marked input and a
relative origin for an ordinary input. -/
@[expose] noncomputable def hmsosSampledShell_vacuumChildMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ s : ℝ)
    (mark : Bool) {n : ℕ} (pin : Fin n)
    (K : (Fin n → JetLeg × Q[Γ]) → ℂ) : ℝ :=
  (if mark then 1 else (s ^ 2)⁻¹) *
    ∑ y : {y : Fin n → JetLeg × Q[Γ] // (y pin).2 = 0},
      let f (t : Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
        ‖K (fun j => ((y.val j).1, (y.val j).2 + t))‖
      if mark then ∑ t, f t else f 0

private theorem sampledVacuum_castMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ s : ℝ)
    (mark : Bool) {m n : ℕ} (h : m = n) (pin : Fin n)
    (K : (Fin n → JetLeg × Q[Γ]) → ℂ) :
    hmsosSampledShell_vacuumChildMass Γ κ s mark (Fin.cast h.symm pin)
      (fun y => K (y ∘ Fin.cast h.symm)) =
      hmsosSampledShell_vacuumChildMass Γ κ s mark pin K := by
  subst m
  rfl

/-- A normalized child mass is nonnegative at every colour. -/
theorem hmsosSampledShell_vacuumChildMass_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ s : ℝ)
    (mark : Bool) {n : ℕ} (pin : Fin n) (K : (Fin n → JetLeg × Q[Γ]) → ℂ) :
    0 ≤ hmsosSampledShell_vacuumChildMass Γ κ s mark pin K := by
  classical
  unfold hmsosSampledShell_vacuumChildMass
  apply mul_nonneg
  · split_ifs <;> positivity
  · apply Finset.sum_nonneg
    intro y _
    dsimp only
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private theorem sampledVacuum_occurrenceNorm_le
    {X Y : Type*} [Fintype X] [Fintype Y] (F : ℂ) (P : X → ℂ) (W : X → Y → ℂ) :
    ‖F * (∑ x, P x * ∑ y, W x y)‖ ≤ ‖F‖ * (∑ y, ∑ x, ‖P x * W x y‖) := by
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg F)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

set_option backward.isDefEq.respectTransparency false in
/-- At fixed incoming degrees and colours the full measured position
sum is bounded by a product of the original child masses. The Wick
tree is rooted at a marked input, so ordinary children pay no volume
factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumColourEngineering_sum_le
    {d r : ℕ} (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (mark : Fin (r + 1) → Bool) (hMark : ∃ i, mark i)
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hut : ∀ l m, u l m = u (l.1, l.2 - m.2) (m.1, 0))
    {κ s Λ ρ c : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hGram : ∀ l m, u l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hp : ∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ)
    (hm : ∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ)
    (K : (i : Fin (r + 1)) → (Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) → ℂ)
    (hK : ∀ i, ¬ mark i → ∀ y t, K i (fun j => ((y j).1, (y j).2 + t)) = K i y) :
    ‖∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c K y‖ ≤
      ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r *
        ∏ i, hmsosSampledShell_vacuumChildMass Γ κ s (mark i) 0 (K i) := by
  classical
  let f i := 2 * ((k i).val + 1)
  let slot := (jetKernelOneStepInputEnum f).symm
  let colour j := b (slot j).1 (slot j).2
  let role := firstTreeChoiceRole colour Finset.univ
  let m := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let pins := Finset.univ.filter (fun i => mark i)
  have hmem (i : Fin (r + 1)) : i ∈ pins ↔ mark i := by simp [pins]
  obtain ⟨root, hroot⟩ := hMark
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    have hlen (i : Fin (r + 1)) : (a.words i).length = f i := by
      simp only [a, firstTreeOccurrenceRelabel, List.length_map, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_ofFn]
    let p (i : Fin (r + 1)) := Fin.cast (hlen i).symm (0 : Fin (f i))
    let L (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      K i (y ∘ Fin.cast (hlen i).symm)
    have hL (i : Fin (r + 1)) (hi : i ∉ pins) y t :
        L i (fun j => ((y j).1, (y j).2 + t)) = L i y :=
      hK i (fun h => hi ((hmem i).mpr h)) (y ∘ Fin.cast (hlen i).symm) t
    have habs := hmsosSampledShell_vacuumChannels_absoluteMass_le_of_degreeReserve
      Γ hκ hs hΛ hρ hc hReserve u hut A B hGram hA hB hp hm
        (witnessLastMode_vacuumRole_external_eq_zero colour) a pins root ((hmem root).mpr hroot) p L hL
    have hMass (i : Fin (r + 1)) :
        (if i ∈ pins then 1 else (s ^ 2)⁻¹) *
          (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (p i)).2 = 0},
            let F (t : Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
              ‖L i (fun j => ((y.val j).1, (y.val j).2 + t))‖
            if i ∈ pins then ∑ t, F t else F 0) =
        hmsosSampledShell_vacuumChildMass Γ κ s (mark i) 0 (K i) := by
      rw [← sampledVacuum_castMass Γ κ s (mark i) (hlen i) 0 (K i)]
      simp only [hmem, hmsosSampledShell_vacuumChildMass, p, L]
    let F : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (ρ : ℂ)^2)^q
    let Z := Fin (q + q + m) → JetLeg × Q[Γ]
    let P (z : Z) := ∏ i, L i (z ∘ (a.words i).get)
    let W (z : Z) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance u (fun j => z (Fin.castAdd m j)))
        h.1.val h.2.val
    have hCount : ‖F‖ * (∑ h, ∑ z, ‖P z * W z h‖) ≤
        ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r *
          ∏ i, hmsosSampledShell_vacuumChildMass Γ κ s (mark i) 0 (K i) := by
      dsimp only at habs
      simpa only [hMass, F, P, W, m] using habs
    rw [hmsosSampledShell_vacuumColourEngineering_eq_occurrenceSum Γ k b u ρ c K hb]
    exact (sampledVacuum_occurrenceNorm_le F P W).trans hCount
  · have hB' : 0 ≤ witnessLastModeVacuumBranching Λ r := by
      unfold witnessLastModeVacuumBranching
      split_ifs <;> positivity
    have hz (y : (i : Fin (r + 1)) → Fin (f i) → JetLeg × Q[Γ]) :
        hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c K y = 0 := by
      have hb' := hb
      dsimp only [role, colour, q, slot, f] at hb'
      dsimp only [hmsosSampledShell_vacuumColourEngineering]
      rw [dite_eq_right hb']
    simp only [hz, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB')
      (Finset.prod_nonneg fun i _ => hmsosSampledShell_vacuumChildMass_nonneg Γ κ s (mark i) 0 (K i))

set_option backward.isDefEq.respectTransparency false in
/-- Bound the full physical marked vacuum increment at one connected
order by the ordinary relative and marked absolute child masses
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumRow_sub_norm_le_colourMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {κ ρ s c Λ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hΛ : 0 ≤ Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    let coeff := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    let C (mark : Bool) (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) :=
      hmsosSampledShell_vacuumColourChild Γ ρ s k b (fun w => coeff (mark, w))
    (∀ k b y t, C false k b (fun j => ((y j).1, (y j).2 + t)) = C false k b y) →
    ‖row K r - row 0 r‖ ≤
      ∑ mark : Fin (r + 1) → Bool with ∃ i, mark i,
        ∑ k : Fin (r + 1) → Fin d,
          ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
            ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r *
              ∏ i, hmsosSampledShell_vacuumChildMass Γ κ s (mark i) 0 (C (mark i) (k i) (b i)) := by
  classical
  intro u hGram hA hB hp hm row coeff C hC
  dsimp only [row]
  rw [hmsosSampledShell_gridVacuumRow_sub_eq_colourEngineering Γ τ hτ grid site G j g hg
    κ ρ s c hρ hs hc U hU K r]
  have htrans (l m : JetLeg × Q[Γ]) : u l m = u (l.1, l.2 - m.2) (m.1, 0) := by
    simp only [u, finiteVolumeJetBBFUnitPairing, sub_zero]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun mark hmark =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)))
  exact hmsosSampledShell_vacuumColourEngineering_sum_le Γ k b mark (Finset.mem_filter.mp hmark).2
    u htrans hκ hs hΛ hρ hc.le hReserve A B hGram hA hB hp hm
      (fun i => C (mark i) (k i) (b i)) (fun i hi => by
        have hfalse : mark i = false := Bool.eq_false_iff.mpr hi
        rw [hfalse]
        exact hC (k i) (b i))

end TiltedIsing.Impl.Transfer
