-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourRows
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrderSum
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedUnitChannels
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder
import Mathlib.Tactic

/-! # Unit Gram coordinates for a complete vacuum colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The engineering coefficient in a fixed colour of a complete child. -/
@[expose] noncomputable def hmsosSampledShell_vacuumColourChild
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (ρ s : ℝ) (k : Fin d)
    (b : Fin (2 * (k.val + 1)) → Bool)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (y : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ]) : ℂ :=
  if ∀ t, decide ((y t).1.1.val % 2 = 0) = b t then
    (hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, y⟩ : ℂ) * K ⟨k, y⟩
  else 0

/-- The signed fixed-colour contraction after the degree and derivative
powers are moved onto the input words. -/
@[expose] noncomputable def hmsosSampledShell_vacuumColourEngineering
    {d r : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (ρ c : ℝ)
    (K : (i : Fin (r + 1)) → (Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) → ℂ)
    (y : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) : ℂ :=
  let f i := 2 * ((k i).val + 1)
  let slot := (jetKernelOneStepInputEnum f).symm
  let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
  let m := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  if h : firstTreeRoleCount role .fastWhite = q then
    let σ := firstTreeBalancedRoleEnum role h
    let coord (j : Fin (q + q + m)) := y (slot (σ j)).1 (slot (σ j)).2
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let C := jetKernelOneStepCovariance u (coord ∘ Fin.castAdd m)
    (((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (ρ : ℂ)^2)^q) *
      ((∏ i, K i (y i)) *
        ∑ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a C H.1.val H.2.val)
  else 0

set_option backward.isDefEq.respectTransparency false in
private theorem sampledVacuumColour_engineeringProduct
    {d r q m : ℕ} (Γ : AddSubgroup (ℤ × ℤ)) (ρ s c : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (k : Fin (r + 1) → Fin d)
    (y : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ])
    (e : Fin (q + q + m) ≃ JetKernelOneStepInputSlots (fun i => 2 * ((k i).val + 1)))
    (hm : m = 0) (K : Fin (r + 1) → ℂ) :
    let α (j : Fin (q + q + m)) := y (e j).1 (e j).2
    let L (i : Fin q) := α (Fin.castAdd m (Fin.castAdd q i))
    let R (i : Fin q) := α (Fin.castAdd m (Fin.natAdd q i))
    let D := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
    ((c : ℂ) / (ρ : ℂ)^2)^q *
        (∏ i, (hmsosSampledFiniteMixedWeight Γ s ρ ⟨k i, y i⟩ : ℂ) * K i) =
      ((c * s : ℝ) : ℂ)^q * (s : ℂ)^D * (∏ i, K i) := by
  intro α L R D
  have hcard := Fintype.card_congr e
  change Fintype.card (Fin (q + q + m)) =
    Fintype.card (Σ i : Fin (r + 1), Fin (2 * ((k i).val + 1))) at hcard
  rw [Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin, hm, Nat.add_zero] at hcard
  let order (u : JetKernelOneStepInputSlots (fun i => 2 * ((k i).val + 1))) :=
    (y u.1 u.2).1.2.order
  have htotal : (∑ i, jetWordOrder (fun j => (y i j).1)) = D := by
    change (∑ i, ∑ j, order ⟨i, j⟩) = _
    rw [← Fintype.sum_sigma' (fun i j => order ⟨i, j⟩)]
    rw [← e.sum_comp order, Fin.sum_univ_add, Fin.sum_univ_add]
    have hEmpty : (∑ j : Fin m, order (e (Fin.natAdd (q + q) j))) = 0 := by
      have : IsEmpty (Fin m) := by rw [hm]; infer_instance
      exact Fintype.sum_empty _
    rw [hEmpty, add_zero]
  let b : ℂ := (ρ * Real.sqrt s : ℝ)
  have hb : b ^ 2 = (ρ : ℂ) ^ 2 * (s : ℂ) := by
    have hsq : (↑(Real.sqrt s) : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
    simp only [b, Complex.ofReal_mul, mul_pow, hsq]
  have hw (i : Fin (r + 1)) :
      (hmsosSampledFiniteMixedWeight Γ s ρ ⟨k i, y i⟩ : ℂ) =
        b ^ (2 * ((k i).val + 1)) * (s : ℂ)^jetWordOrder (fun j => (y i j).1) := by
    simp only [hmsosSampledFiniteMixedWeight, b, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  have hcancel : ((c : ℂ) / (ρ : ℂ)^2) * ((ρ : ℂ)^2 * (s : ℂ)) = (c : ℂ) * (s : ℂ) := by
    have h : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    field_simp
  rw [Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => hw i),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    htotal, ← hcard, ← two_mul q, pow_mul b, hb]
  calc
    _ = (((c : ℂ) / (ρ : ℂ)^2) ^ q * ((ρ : ℂ)^2 * (s : ℂ))^q) *
        (s : ℂ)^D * (∏ i, K i) := by ac_rfl
    _ = _ := by rw [← mul_pow, hcancel, Complex.ofReal_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem sampledVacuum_colour_scaledCumulant
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {r q m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
    (ha : ∀ i, Even (a.words i).length)
    (L R : Fin q → JetLeg × Q[Γ])
    (hL : ∀ i, (L i).1.1.val % 2 = 0) (hR : ∀ i, (R i).1.1.val % 2 = 1) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R j))
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (c * s) (L i) (R j)
    let D := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
    renormalizedVertexCumulant a C =
      ((c * s : ℝ) : ℂ)^q * (s : ℂ)^D *
        ∑ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a J H.1.val H.2.val := by
  intro C J D
  rw [renormalizedVertexCumulant_eq_sum_sourceRGWickHistory a ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  calc
    _ = renormalizedVertexBBFChannel a C H.1.val H.2.val := by
      unfold renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
      ac_rfl
    _ = _ := hmsosSampledShell_gridChannel_eq_scaledUnit Γ τ g hs (mul_pos hc hs) a H L R hL hR

private theorem sampledVacuum_colour_pairRoles
    {Q : Type} {N : ℕ} (coord : Fin N → JetLeg × Q) (colour : Fin N → Bool)
    (hcol : ∀ i, decide ((coord i).1.1.val % 2 = 0) = colour i) :
    let role := firstTreeChoiceRole colour Finset.univ
    let m := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (h : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role h
    (∀ i : Fin q, (coord (σ (Fin.castAdd m (Fin.castAdd q i)))).1.1.val % 2 = 0) ∧
    ∀ i : Fin q, (coord (σ (Fin.castAdd m (Fin.natAdd q i)))).1.1.val % 2 = 1 := by
  intro role m q h σ
  constructor
  · intro i
    let j := σ (Fin.castAdd m (Fin.castAdd q i))
    have hj : role j = .fastBlack := firstTreeBalancedRoleEnum_black role h i
    by_contra hn
    change firstTreeChoiceRole colour Finset.univ j = .fastBlack at hj
    have hz : (coord j).1.1.val % 2 = 0 := by
      simpa [firstTreeChoiceRole, ← hcol] using hj
    exact hn hz
  · intro i
    let j := σ (Fin.castAdd m (Fin.natAdd q i))
    have hj : role j = .fastWhite := firstTreeBalancedRoleEnum_white role h i
    have hn : (coord j).1.1.val % 2 ≠ 0 := by
      intro hz
      change firstTreeChoiceRole colour Finset.univ j = .fastWhite at hj
      simp [firstTreeChoiceRole, ← hcol, hz] at hj
    change (coord j).1.1.val % 2 = 1
    omega

private theorem sampledVacuum_colour_moveWeight (t x y z A B : ℂ) (h : A * x = B * y) :
    (t * y) * (B * z) = (t * A) * (x * z) := by
  calc
    _ = t * (B * y) * z := by ring
    _ = t * (A * x) * z := by rw [h]
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed slot colour the actual measured scalar equals the unit
Gram contraction with the exact engineering weights (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumColour_eq_engineering
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    {n d r : ℕ} {s ρ c : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hc : 0 < c)
    (C : Matrix (Fin n) (Fin n) ℂ) (slot : JetLeg × Q[Γ] → Fin n)
    (hC : ∀ l m, C (slot l) (slot m) =
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m))
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (K : Fin (r + 1) → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (y : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) :
    (((r + 1).factorial : ℂ)⁻¹ * ∏ i, K i ⟨k i, y i⟩) *
        (if ∀ i t, decide ((y i t).1.1.val % 2 = 0) = b i t then
          hmsosSampledShell_vacuumColourCumulant y b C slot slot else 0) =
      hmsosSampledShell_vacuumColourEngineering Γ k b
        (finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)) ρ c
        (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i) (K i)) y := by
  classical
  let f i := 2 * ((k i).val + 1)
  let e := (jetKernelOneStepInputEnum f).symm
  let colour j := b (e j).1 (e j).2
  let role := firstTreeChoiceRole colour Finset.univ
  let m := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let Label j := y (e j).1 (e j).2
  let cK (i : Fin (r + 1)) := K i ⟨k i, y i⟩
  let W (i : Fin (r + 1)) : ℂ := hmsosSampledFiniteMixedWeight Γ s ρ ⟨k i, y i⟩
  let Child (i : Fin (r + 1)) :=
    hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i) (K i) (y i)
  by_cases hy : ∀ i t, decide ((y i t).1.1.val % 2 = 0) = b i t
  · rw [ite_eq_left hy]
    have hChild (i : Fin (r + 1)) : Child i = W i * cK i := ite_eq_left (hy i)
    change _ = hmsosSampledShell_vacuumColourEngineering Γ k b
      (finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)) ρ c
      (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i) (K i)) y
    unfold hmsosSampledShell_vacuumColourCumulant hmsosSampledShell_vacuumColourEngineering
    dsimp only
    by_cases hbal : firstTreeRoleCount role .fastWhite = q
    · have hlabel (j) : decide ((Label j).1.1.val % 2 = 0) = colour j :=
        hy (e j).1 (e j).2
      obtain ⟨hL, hR⟩ := sampledVacuum_colour_pairRoles Label colour hlabel hbal
      let σ := firstTreeBalancedRoleEnum role hbal
      let coord := Label ∘ σ
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
      let L (i : Fin q) := coord (Fin.castAdd m (Fin.castAdd q i))
      let R (i : Fin q) := coord (Fin.castAdd m (Fin.natAdd q i))
      have ha (i) : Even (a.words i).length := by
        simp only [a, firstTreeOccurrenceRelabel, List.length_map, jetKernelOneStepInputFamily,
          jetKernelOneStepInputWords, List.length_ofFn]
        exact even_two_mul _
      let Lc : Matrix (Fin q) (Fin q) ℂ := fun i j => C (slot (L i)) (slot (R j))
      let C₀ : Matrix (Fin q) (Fin q) ℂ := fun i j =>
        finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R j))
      let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
        finiteVolumeJetBBFUnitPairing Γ τ g s (c * s) (L i) (R j)
      let D := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
      let bfac : ℂ := ((c : ℂ) / (ρ : ℂ)^2)^q
      let sfac : ℂ := ((c * s : ℝ) : ℂ)^q * (s : ℂ)^D
      let Wsum := ∑ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        renormalizedVertexBBFChannel a J H.1.val H.2.val
      have hEq : Lc = C₀ := Matrix.ext fun i j => hC (L i) (R j)
      have hscale : renormalizedVertexCumulant a Lc = sfac * Wsum :=
        (congrArg (renormalizedVertexCumulant a) hEq).trans
          (sampledVacuum_colour_scaledCumulant Γ τ g hs hc a ha L R hL hR)
      have hprod : bfac * (∏ i, W i * cK i) = sfac * (∏ i, cK i) :=
        sampledVacuumColour_engineeringProduct Γ ρ s c hρ hs k y (σ.trans e)
          (witnessLastMode_vacuumRole_external_eq_zero colour) cK
      simp only [role, colour, e, f, q] at hbal
      simp only [dite_eq_left hbal]
      change (((r + 1).factorial : ℂ)⁻¹ * ∏ i, cK i) * renormalizedVertexCumulant a Lc =
        (((r + 1).factorial : ℂ)⁻¹ * bfac) * ((∏ i, Child i) * Wsum)
      rw [hscale, Finset.prod_congr rfl (fun i _ => hChild i)]
      exact sampledVacuum_colour_moveWeight _ _ _ _ _ _ hprod
    · simp only [f, e, colour, role, q] at hbal
      simp only [dite_eq_right hbal, mul_zero]
  · have hbad : ∃ i, ¬ ∀ t, decide ((y i t).1.1.val % 2 = 0) = b i t := by
      by_contra! h
      exact hy h
    obtain ⟨i, hi⟩ := hbad
    have hz : Child i = 0 := ite_eq_right hi
    rw [ite_eq_right hy, mul_zero]
    unfold hmsosSampledShell_vacuumColourEngineering
    dsimp only
    split
    · have hprod : (∏ i, Child i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      rw [show (∏ i, hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i) (K i) (y i)) =
        ∏ i, Child i from rfl, hprod, zero_mul, mul_zero]
    · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The measured vacuum increment in unit Gram coordinates, indexed
by the complete incoming degree and colour before summing positions
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumRow_sub_eq_colourEngineering
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    (κ ρ s c : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ) :
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    let coeff := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    row K r - row 0 r =
      ∑ mark : Fin (r + 1) → Bool with ∃ i, mark i,
        ∑ k : Fin (r + 1) → Fin d,
          ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
            ∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c
              (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i)
                (fun w => coeff (mark i, w))) y := by
  intro row u coeff
  dsimp only [row]
  rw [hmsosSampledShell_gridVacuumRow_sub_eq_colourRows Γ τ grid site G j κ ρ s hρ hs U hU K r]
  let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
    ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) * G.eigenvalue j a *
      finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
  have hC (l m : JetLeg × Q[Γ]) :
      C (slot l) (slot m) =
        finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m) := by
    simpa only [C, Matrix.of_apply, slot, Equiv.apply_symm_apply] using
      hmsosSampledShell_measuredCovariance_eq_gridPairing Γ τ hτ grid site G j g hg (slot l) (slot m)
  refine Finset.sum_congr rfl fun mark _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
  exact hmsosSampledShell_vacuumColour_eq_engineering Γ τ g hs hρ hc C slot hC k b
    (fun i w => coeff (mark i, w)) y

end TiltedIsing.Impl.Transfer
