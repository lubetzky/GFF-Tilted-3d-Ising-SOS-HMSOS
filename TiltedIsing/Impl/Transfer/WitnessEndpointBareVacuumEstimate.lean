-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumTransport
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumFieldCost
import all TiltedIsing.Impl.Transfer.WitnessEndpointVacuumDatum
import Mathlib.Tactic

/-! # Anchored mass of the actual mixed vacuum contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem vacuumOrdinary_pinned_mass
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ s : ℝ) (hs : 0 < s)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) (i : Fin (r + 1))
    (pivot : Fin (d.family.words i).length) :
    (∑ y : {y : Fin (d.family.words i).length → JetLeg × Q[Γ] // (y pivot).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖((d.degree i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s (u i) (d.degree i) (d.color i)
          ((fun j => (y.val j).1) ∘ Fin.cast (d.length i).symm)
          ((fun j => (y.val j).2) ∘ Fin.cast (d.length i).symm)‖) =
      finiteVolumeJetChartColorMass Γ (u i) (d.degree i) (d.color i) := by
  let ei := finCongr (d.length i)
  let X := JetLeg × Q[Γ]
  let G := {y : Fin (d.degree i + 2) → X // (y (ei pivot)).2 = 0}
  let F := {y : Fin (d.family.words i).length → X // (y pivot).2 = 0}
  let reindex : G ≃ F :=
    { toFun := fun y => ⟨y.val ∘ ei, y.property⟩
      invFun := fun y => ⟨y.val ∘ ei.symm, by simpa [Function.comp_apply] using y.property⟩
      left_inv := by intro y; ext j <;> simp [Function.comp_apply]
      right_inv := by intro y; ext j <;> simp [Function.comp_apply] }
  have hcast {m n : ℕ} (h : m = n) (z : Fin n → Q[Γ]) :
      finiteVolumeJetBBFPositionWeight Γ κ s (z ∘ Fin.cast h) =
        finiteVolumeJetBBFPositionWeight Γ κ s z := by
    subst n
    rfl
  have hterm (y : G) :
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => ((reindex y).val j).2)) *
        ‖((d.degree i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s (u i) (d.degree i) (d.color i)
          ((fun j => ((reindex y).val j).1) ∘ Fin.cast (d.length i).symm)
          ((fun j => ((reindex y).val j).2) ∘ Fin.cast (d.length i).symm)‖ =
      ((d.degree i + 2).factorial : ℝ)⁻¹ *
        (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
          ‖finiteVolumeBBFRescaledInput Γ τ κ s (u i) (d.degree i) (d.color i)
            (fun j => (y.val j).1) (fun j => (y.val j).2)‖) := by
    change ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      ((fun j => (y.val j).2) ∘ Fin.cast (d.length i))) *
        ‖((d.degree i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s (u i) (d.degree i) (d.color i)
          ((fun j => (y.val (ei j)).1) ∘ Fin.cast (d.length i).symm)
          ((fun j => (y.val (ei j)).2) ∘ Fin.cast (d.length i).symm)‖ = _
    rw [hcast]
    have he (j : Fin (d.degree i + 2)) : ei (Fin.cast (d.length i).symm j) = j :=
      ei.apply_symm_apply j
    have ha : (fun j => (y.val (ei j)).1) ∘ Fin.cast (d.length i).symm =
        fun j => (y.val j).1 := funext fun j => congrArg (fun j => (y.val j).1) (he j)
    have hx : (fun j => (y.val (ei j)).2) ∘ Fin.cast (d.length i).symm =
        fun j => (y.val j).2 := funext fun j => congrArg (fun j => (y.val j).2) (he j)
    rw [ha, hx, norm_mul, norm_inv, Complex.norm_natCast]
    ring
  rw [← reindex.sum_comp]
  simp only [hterm, ← Finset.mul_sum]
  have hmass := finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs (u i)
    (d.degree i) (d.color i) (ei pivot)
  rw [tsum_fintype] at hmass
  rw [hmass]
  have hfac : ((d.degree i + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- A field-free mixed shell datum is bounded by its absolute marked
row, the actual relative ordinary colour masses, and the vacuum tree
count. The shell normalization restores (s^2), with no volume factor
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedVacuumUnit_le_of_quotientBounds
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : SourceRGVacuumColorDatum (r + 1)) (root err : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ ω z, ‖τ ω z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H) :
    let Γ := torusFirstStepModePeriodLattice T
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let mark (z : Fin (a.degree root + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let p := Fin.cast (a.length root) (pivot root)
    let M := witnessEndpointBareRootSector Γ κ ρ s anchor (a.color root) mark p
    let q := firstTreeRoleCount (jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))) .fastBlack
    let J' := witnessEndpointBareUnitPairing Γ τ g s cGram
    let K := witnessEndpointBareVacuumUnitInput y rB rW out Y a root err τ κ ρ s X U
    ‖jetKernelOneStepContraction a.family J' K
      (fun j => (Fin.cast a.vacuum j).elim0) (fun j => (Fin.cast a.vacuum j).elim0)‖ ≤
      s ^ 2 * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.family.blackVertex a.family.whiteVertex j = i})) : ℝ) *
        ((M * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)) * Λ ^ r)) := by
  intro Γ J hline hgram hA hB u mark p M q J' K
  let black (l : JetLeg) : JetLeg := (jetBlackLabel (infraredLabelFlavor l.1), l.2)
  let white (l : JetLeg) : JetLeg := (jetWhiteLabel (infraredLabelFlavor l.1), l.2)
  have htrans (z : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      J' (l.1, l.2 + z) (m.1, m.2 + z) = J' l m := by
    simp only [J', witnessEndpointBareUnitPairing, finiteVolumeJetBBFUnitPairing,
      add_sub_add_right_eq_sub]
  let N (i : Fin (r + 1)) := if i = root then M else
    finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) (t : Q[Γ]) :
      ‖K i α (fun j => x j + t)‖ = ‖K i α x‖ := by
    simp only [K, witnessEndpointBareVacuumUnitInput, ite_eq_right hi]
    exact congrArg (fun c : ℂ => ‖((a.degree i + 2).factorial : ℂ)⁻¹ * c‖)
      (finiteVolumeBBFRescaledInput_translate Γ τ κ s (u i) (a.degree i) (a.color i)
        (α ∘ Fin.cast (a.length i).symm) (x ∘ Fin.cast (a.length i).symm) t)
  have hroot :
      (∑ z : Fin (a.family.words root).length → JetLeg × Q[Γ],
        (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2)) *
          finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z (pivot root)).2)) *
            ‖K root (fun j => (z j).1) (fun j => (z j).2)‖) ≤ N root := by
    let e := finCongr (a.length root)
    let G := Fin (a.degree root + 2) → JetLeg × Q[Γ]
    let F := Fin (a.family.words root).length → JetLeg × Q[Γ]
    let E : G ≃ F :=
      { toFun := fun z => z ∘ e
        invFun := fun z => z ∘ e.symm
        left_inv := by intro z; funext j; simp [Function.comp_apply]
        right_inv := by intro z; funext j; simp [Function.comp_apply] }
    rw [← E.sum_comp]
    simp only [N, ite_true, M, witnessEndpointBareRootSector, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    have hcast {m n : ℕ} (h : m = n) (x : Fin n → Q[Γ]) :
        finiteVolumeJetBBFPositionWeight Γ κ s (x ∘ Fin.cast h) =
          finiteVolumeJetBBFPositionWeight Γ κ s x := by
      subst n
      rfl
    have hword : (fun j => (((E z) (Fin.cast (a.length root).symm j)).1,
        ((E z) (Fin.cast (a.length root).symm j)).2)) = z := by
      funext j
      have he : e (Fin.cast (a.length root).symm j) = j := e.apply_symm_apply j
      change ((z (e (Fin.cast (a.length root).symm j))).1,
        (z (e (Fin.cast (a.length root).symm j))).2) = _
      rw [he]
    have hmask : a.mask root (fun j => ((E z) j).1) ↔
        (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root := by
      rw [← jetKernelOneStepWordColorMask_iff]
      constructor
      · intro h j
        have hj := h (Fin.cast (a.length root).symm j)
        change ((z (e (e.symm j))).1.1.val % 2 = 0 ↔ a.color root (e (e.symm j)) = true) at hj
        simpa only [e.apply_symm_apply] using hj
      · intro h j
        exact h (Fin.cast (a.length root) j)
    let L : ℂ := ((ρ ^ (a.degree root + 2) *
      (Real.sqrt s) ^ (a.degree root + 2) : ℝ) : ℂ)
    have hnorm : ‖L‖ = (ρ * Real.sqrt s) ^ (a.degree root + 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    let W := (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
      finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z p).2)
    have hweight : (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      (fun j => ((E z) j).2)) *
      finiteVolumeJetBBFLineWeight Γ κ s (anchor - ((E z) (pivot root)).2)) = W := by
      change (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
        ((fun j => (z j).2) ∘ Fin.cast (a.length root))) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z p).2)) = _
      rw [hcast]
    have hrow : K root (fun j => ((E z) j).1) (fun j => ((E z) j).2) =
        if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root then L * mark z else 0 := by
      simp only [K, witnessEndpointBareVacuumUnitInput, ite_true, hmask, hword, L, mark]
    rw [hweight, hrow, ← hnorm]
    change W * ‖if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root
      then L * mark z else 0‖ ≤
        ‖L‖ * (if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root
          then W * ‖mark z‖ else 0)
    split_ifs
    · rw [norm_mul, mul_left_comm]
    · rw [norm_zero, mul_zero, mul_zero]
  have h := witnessEndpoint_quotientAnchoredVacuum_le Γ a.family a.vacuum J' htrans κ s Λ hκ hs hΛ
    (fun l m => hline (black l) (white m)) root pivot anchor K hK N
    (fun l => A (black l.1, l.2)) (fun m => B (white m.1, m.2))
    (fun l m => hgram (black l.1, l.2) (white m.1, m.2)) (fun _ => hA _) (fun _ => hB _)
    (fun i => (a.length i).symm ▸ a.even i) (fun i hi => by
      simpa only [K, N, witnessEndpointBareVacuumUnitInput, ite_eq_right hi] using
        (vacuumOrdinary_pinned_mass a Γ τ hτ κ s hs u i (pivot i)).le) hroot
  have hprod : (∏ i, N i) = M *
      ∏ i ∈ Finset.univ.erase root, finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i) := by
    rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ root)]
    simp only [N, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  simpa only [hprod] using h

set_option backward.isDefEq.respectTransparency false in
/-- The physical field-free coefficient, including its branching
factorial, uses the existing complete-degree branching majorant at
zero outgoing weight (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedVacuum_le_of_quotientBounds
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : SourceRGVacuumColorDatum (r + 1)) (root err : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ ω z, ‖τ ω z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H) :
    let Γ := torusFirstStepModePeriodLattice T
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let mark (z : Fin (a.degree root + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let p := Fin.cast (a.length root) (pivot root)
    let M := witnessEndpointBareRootSector Γ κ ρ s anchor (a.color root) mark p
    let q := firstTreeRoleCount (jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))) .fastBlack
    let J' := witnessEndpointBareUnitPairing Γ τ g s cGram
    let K := witnessEndpointBareVacuumUnitInput y rB rW out Y a root err τ κ ρ s X U
    let F := (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
      (((cGram * s : ℝ) : ℂ)⁻¹) ^ q
    ‖((r + 1).factorial : ℂ)⁻¹ * (F⁻¹ * jetKernelOneStepContraction a.family J' K
      (fun j => (Fin.cast a.vacuum j).elim0) (fun j => (Fin.cast a.vacuum j).elim0))‖ ≤
      (s ^ 2 / 4) * jetKernelOneStepCountedBranching (fun i => a.degree i + 2)
        0 (Real.sqrt cGram / ρ) Λ *
        (M * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)) := by
  intro Γ J hline hgram hA hB u mark p M q J' K F
  let t := Real.sqrt cGram / ρ
  let f (i : Fin (r + 1)) := a.degree i + 2
  let N := M * ∏ i ∈ Finset.univ.erase root,
    finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)
  let Z := jetKernelOneStepContraction a.family J' K
    (fun j => (Fin.cast a.vacuum j).elim0) (fun j => (Fin.cast a.vacuum j).elim0)
  have hF : ‖F⁻¹‖ = t ^ (q + q) := witnessEndpoint_bareVacuum_inverseNorm a ρ s cGram hρ hs hcGram
  have hdeg : (∑ i, f i) = q + q := witnessEndpoint_vacuum_total_degree a
  have hcap (i : Fin (r + 1)) : Nat.card {j : Fin q ⊕ Fin q //
        Sum.elim a.family.blackVertex a.family.whiteVertex j = i} = f i :=
    (witnessEndpoint_vacuum_capacity a.family a.vacuum i).trans (a.length i)
  have hz := witnessEndpoint_bareMixedVacuumUnit_le_of_quotientBounds y rB rW out Y a root err
    pivot anchor τ hτ g κ ρ s cGram Λ hκ hρ hs hΛ X U A B hline hgram hA hB
  have hz' : ‖Z‖ ≤ s ^ 2 * ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ) *
      (N * Λ ^ r)) := by
    change ‖Z‖ ≤ s ^ 2 * ((Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => Nat.card {j : Fin q ⊕ Fin q //
        Sum.elim a.family.blackVertex a.family.whiteVertex j = i})) : ℝ) * (N * Λ ^ r)) at hz
    rw [show (fun i => Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim a.family.blackVertex a.family.whiteVertex j = i}) = f from funext hcap] at hz
    exact hz
  change ‖((r + 1).factorial : ℂ)⁻¹ * (F⁻¹ * Z)‖ ≤
    (s ^ 2 / 4) * jetKernelOneStepCountedBranching f 0 t Λ * N
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, hF, ← hdeg, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' (by dsimp [t]; positivity))
    (by positivity)).trans_eq ?_
  rw [witnessEndpoint_bareVacuum_countedBranching, Nat.add_sub_cancel_right]
  ring

end TiltedIsing.Impl.Transfer
