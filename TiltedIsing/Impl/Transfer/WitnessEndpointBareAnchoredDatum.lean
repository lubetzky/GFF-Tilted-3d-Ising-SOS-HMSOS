-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareEngineering
public import TiltedIsing.Impl.Transfer.WitnessEndpointQuotientAnchoredMass
import all TiltedIsing.Impl.Transfer.WitnessEndpointQuotientMixedChartMass
import Mathlib.Tactic

/-! # Anchored mass of the actual mixed unit contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Each signed block of the mixed physical shell has anchored output
mass bounded by its selected tree count, the actual absolute insertion
row, and the ordinary colour masses. The error row uses the chart
discrepancy with the same normalization as an ordinary chart. This
bound holds in unit coordinates and after restoring the physical
half-scale weight, field normalization, and branching factorial
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedAnchoredDatum_le
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : JetKernelOneStepColorDatum (r + 1)) (root err : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (anchor : Q[torusFirstStepModePeriodLattice T])
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (κ ρ s Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (J : JetLeg × Q[torusFirstStepModePeriodLattice T] →
      JetLeg × Q[torusFirstStepModePeriodLattice T] → ℂ)
    (ht : ∀ t l m, J (l.1, l.2 + t) (m.1, m.2 + t) = J l m)
    (hline : ∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight
      (torusFirstStepModePeriodLattice T) κ s x) ≤ Λ / s ^ 2)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H)
    (hg : ∀ l m, J l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1) :
    let Γ := torusFirstStepModePeriodLattice T
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let M := ((ρ ^ (a.degree root + 2) * (Real.sqrt s) ^ (a.degree root + 2) : ℝ) : ℂ)
    let mark (z : Fin (a.degree root + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let R (α : Fin (a.family.words root).length → JetLeg)
        (x : Fin (a.family.words root).length → Q[Γ]) :=
      if a.mask root α then M * mark
        (fun j => (α (Fin.cast (a.length root).symm j), x (Fin.cast (a.length root).symm j)))
      else 0
    let K (i : Fin (r + 1)) : (Fin (a.family.words i).length → JetLeg) →
        (Fin (a.family.words i).length → Q[Γ]) → ℂ :=
      if h : i = root then h.symm ▸ R else fun α x =>
        ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
    let p := Fin.cast (a.length root) (pivot root)
    let N := ‖M‖ * ∑ z : Fin (a.degree root + 2) → JetLeg × Q[Γ],
      if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root then
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
          finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z p).2)) * ‖mark z‖ else 0
    let Z := jetKernelOneStepContraction a.family J K
    let W (t : ℝ) (x : Fin a.external → Q[Γ]) :=
      finiteVolumeJetBBFPositionWeight Γ κ t (Fin.cons anchor x)
    let mass := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin a.pairs ⊕ Fin a.pairs //
          Sum.elim a.family.blackVertex a.family.whiteVertex j = i})) : ℝ) *
        ((N * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)) * Λ ^ r)
    (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
      ((s ^ 2)⁻¹ * W s x) * ‖Z α x‖) ≤ mass ∧
    ∀ (cΓ : ℝ), 0 < cΓ → ∀ ζ : ℂ, ζ ≠ 0 →
      let F (α : Fin a.external → JetLeg) :=
        (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
          (((cΓ * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
      let A (α : Fin a.external → JetLeg) :=
        (ρ ^ a.external * (s / 2) ^ ((a.external : ℝ) / 2 - 2) *
          ‖ζ⁻¹ ^ (a.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) *
          (s / 2) ^ jetWordOrder α
      let C := 4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ a.external * (Real.sqrt cΓ / ρ) ^ (2 * a.pairs)
      (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
        A α * W (s / 2) x * ‖(F α)⁻¹ * Z α x‖) ≤ C * mass := by
  intro Γ u M mark R K p N Z W mass
  have hunit : (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
      ((s ^ 2)⁻¹ * W s x) * ‖Z α x‖) ≤ mass := by
    let Q (i : Fin (r + 1)) := if i = root then N
      else finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i)
    have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (a.family.words i).length → JetLeg)
        (z : Fin (a.family.words i).length → Q[Γ]) (t : Q[Γ]) :
        ‖K i α (fun j => z j + t)‖ = ‖K i α z‖ := by
      simp only [K, dite_eq_right hi, JetKernelOneStepColorDatum.quotientInput]
      exact congrArg (fun c : ℂ => ‖((a.degree i + 2).factorial : ℂ)⁻¹ * c‖)
        (finiteVolumeBBFRescaledInput_translate Γ τ κ s (u i) (a.degree i) (a.color i)
          (α ∘ Fin.cast (a.length i).symm) (z ∘ Fin.cast (a.length i).symm) t)
    refine (witnessEndpoint_quotientAnchoredContraction_le Γ a.family J ht κ s Λ hκ hs hΛ
      hline root pivot anchor K hK Q A B hg hA hB (fun i => (a.length i).symm ▸ a.even i)
      (fun i hi => by
        simpa only [K, dite_eq_right hi, Q, ite_eq_right hi] using
          (quotientInput_pinned_normalized a Γ τ hτ κ s hs u i (pivot i)).le) ?_).trans_eq ?_
    · let e := finCongr (a.length root)
      let G := Fin (a.degree root + 2) → JetLeg × Q[Γ]
      let F := Fin (a.family.words root).length → JetLeg × Q[Γ]
      let E : G ≃ F :=
        { toFun := fun z => z ∘ e
          invFun := fun z => z ∘ e.symm
          left_inv := by
            intro z
            funext j
            change z (e (e.symm j)) = z j
            rw [e.apply_symm_apply]
          right_inv := by
            intro z
            funext j
            change z (e.symm (e j)) = z j
            rw [e.symm_apply_apply] }
      rw [← E.sum_comp]
      simp only [Q, ite_true, N, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      let W := (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z p).2)
      have hw {m n : ℕ} (h : m = n) (x : Fin n → Q[Γ]) :
          finiteVolumeJetBBFPositionWeight Γ κ s (x ∘ Fin.cast h) =
            finiteVolumeJetBBFPositionWeight Γ κ s x := by
        subst n
        rfl
      have hrew : (fun j => (((E z) (Fin.cast (a.length root).symm j)).1,
        ((E z) (Fin.cast (a.length root).symm j)).2)) = z := by
        funext j
        have he : e (Fin.cast (a.length root).symm j) = j := e.apply_symm_apply j
        change ((z (e (Fin.cast (a.length root).symm j))).1,
          (z (e (Fin.cast (a.length root).symm j))).2) = _
        rw [he]
      have hm : a.mask root (fun j => ((E z) j).1) ↔
          (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root :=
        (a.mask_original root (fun j => (z j).1)).trans (jetKernelOneStepWordColorMask_iff _ _)
      have hrow : K root (fun j => ((E z) j).1) (fun j => ((E z) j).2) =
          if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root then M * mark z else 0 := by
        simp only [K, dite_true, R, hrew, hm]
      rw [hrow]
      have hW : (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
          (fun j => ((E z) j).2)) * finiteVolumeJetBBFLineWeight Γ κ s
          (anchor - ((E z) (pivot root)).2)) = W := by
        change (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
          ((fun j => (z j).2) ∘ Fin.cast (a.length root))) *
          finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z p).2)) = _
        rw [hw]
      rw [hW]
      change W * ‖if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root then M * mark z else 0‖ ≤
        ‖M‖ * (if (fun j => decide ((z j).1.1.val % 2 = 0)) = a.color root then W * ‖mark z‖ else 0)
      split_ifs
      · rw [norm_mul]
        exact (mul_left_comm W ‖M‖ ‖mark z‖).le
      · rw [norm_zero, mul_zero, mul_zero]
    · have hprod : (∏ i, Q i) = N * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (a.degree i) (a.color i) := by
        rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ root)]
        simp only [Q, ite_true]
        congr 1
        exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
      rw [hprod]
      rfl
  refine ⟨hunit, ?_⟩
  intro cΓ hcΓ ζ hζ F A' C
  calc
    _ ≤ ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
        C * (((s ^ 2)⁻¹ * W s x) * ‖Z α x‖) := by
      refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun x _ => ?_
      exact witnessEndpoint_bareSelectedHalfScale_le a Γ κ ρ s cΓ hκ hρ hs hcΓ
        ζ hζ anchor α x (Z α x)
    _ = C * (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
        ((s ^ 2)⁻¹ * W s x) * ‖Z α x‖) := by simp_rw [Finset.mul_sum]
    _ ≤ C * mass := mul_le_mul_of_nonneg_left hunit (by dsimp only [C]; positivity)

end TiltedIsing.Impl.Transfer
