-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartBound
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPositiveMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedInputMass
import Mathlib.Tactic

/-! # Degree and color count for the normalized winding chart -/

public section
open Classical
open scoped ENNReal InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual complete degree mass on the bulk input, at the reserved
spatial weight. Its sum is the dimensionless bulk input norm. -/
@[expose] noncomputable def finiteVolumeBBFBulkDegreeMass
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (d : ℕ) : ℝ :=
  (ENNReal.ofReal (ρ ^ (d + 2) * s ^ ((d + 2 : ℝ) / 2 - 2)) * K.degreeNorm κ s d).toReal

theorem finiteVolumeBBFBulkDegreeMass_tsum
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (hK : K.FiniteAt κ ρ s) :
    Summable (finiteVolumeBBFBulkDegreeMass K κ ρ s) ∧
      (∑' d, finiteVolumeBBFBulkDegreeMass K κ ρ s d) = (K.normAt κ ρ s).toReal :=
  ⟨ENNReal.summable_toReal hK.ne,
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hK.ne)).symm⟩

/-- The occurrence counts convert the selected row's field powers
to the product over vertices used by the branching envelope. -/
theorem JetKernelOneStepColorDatum.fieldCosts_eq
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (a τ : ℝ) :
    a ^ d.external * τ ^ (2 * d.pairs) =
      ∏ i, a ^ d.retained i * τ ^ (d.degree i + 2 - d.retained i) := by
  have hle (i : Fin r) : d.retained i ≤ d.degree i + 2 := by
    have hh := Finset.card_le_univ (d.selection i).val
    simpa only [(d.selection i).property, Fintype.card_fin] using hh
  have hs : (∑ i, (d.degree i + 2 - d.retained i)) + ∑ i, d.retained i =
      ∑ i, (d.degree i + 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))
  have hp : (∑ i, (d.degree i + 2 - d.retained i)) = 2 * d.pairs := by
    have he := d.external_eq
    have ht := d.total_degree
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, ← d.external_eq, hp]

/-- With fixed retained counts and selection, the color masks of the
lifted input contribute at most its full weighted degree mass. -/
theorem finiteVolumeBBF_bulk_color_partition
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (hr : 0 < r) (d e : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => d i + 2) e)
    (K : Fin r → JetKernel p) (κ ρ s : ℝ) (hK : ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s) :
    let c (i : Fin r) : ℂ := ((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ) : ℂ)
    (∑ b : JetKernelOneStepColorFiber d e S,
      ∏ i, (jetKernelOneStepDatumOfFiber hr d e S b).inputMass K κ s c i) ≤
      ∏ i, finiteVolumeBBFBulkDegreeMass (K i) κ ρ s (d i) := by
  intro c
  by_cases he : ∀ i, Even (d i + 2)
  · apply (jetKernelOneStepColorFiber_input_partition hr d e S K κ ρ s hK hρ hs c).trans_eq
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [c, finiteVolumeBBFBulkDegreeMass]
    rw [jetKernelOneStep_input_engineering _ (he i) ρ s hρ hs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  · haveI : IsEmpty (JetKernelOneStepColorFiber d e S) := ⟨fun b => he b.property.2.2⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg)

/-- The signed chart of one selected lattice winding term. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.windingChart
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) : FiniteVolumeJetChart Γ :=
  finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r d.pairs d.nonconstant
    (finiteVolumeBBFWindingSelected Γ (q := d.pairs) (n := d.external) d.family
      ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩ (d.liftedInput V τ ρ s) G J)

/-- Sum the signed winding charts over the actual retention and color
indices of the fixed degree vector. -/
@[expose] noncomputable def finiteVolumeBBFWindingChartSum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : Fin (r + 1) → ℕ)
    (V : Fin (r + 1) → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) : FiniteVolumeJetChart Γ :=
  ∑ i : Σ (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
      JetKernelOneStepColorFiber d e.val S,
    (jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2).windingChart
      V Γ τ κ ρ s cGram hρ hs ζ G J

/-- The normalized count combines the winding reserve with the
degree-uniform positive envelope on the full collection of colors. -/
theorem finiteVolumeBBFWindingChartSum_norm_le_of_selected
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : Fin (r + 1) → ℕ)
    (V : Fin (r + 1) → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ κ' ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hV : ∀ i, (V i).FiniteAt κ' ρ s)
    (w a b Λ : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ) :
    let c (i : Fin (r + 1)) : ℂ := ((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ) : ℂ)
    (∀ (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) (B : JetKernelOneStepColorFiber d e.val S),
      let dat := jetKernelOneStepDatumOfFiber (by omega) d e.val S B
      ‖dat.windingChart V Γ τ κ ρ s cGram hρ hs ζ G J‖ ≤ w *
        ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e.val i)) : ℝ) *
          (∏ i, a ^ (e.val i) * b ^ (d i + 2 - e.val i)) *
          ∏ i, dat.inputMass V κ' s c i)) →
    ‖finiteVolumeBBFWindingChartSum d V Γ τ κ ρ s cGram hρ hs ζ G J‖ ≤
      w * (jetKernelOneStepCountedBranching (fun i => d i + 2) a b Λ *
        ∏ i, finiteVolumeBBFBulkDegreeMass (V i) κ' ρ s (d i)) := by
  intro c hd
  let E := jetKernelOneStepRetainedBox d
  let I := Σ (e : {e // e ∈ E})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val), JetKernelOneStepColorFiber d e.val S
  let wind (i : I) := (jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2).windingChart
    V Γ τ κ ρ s cGram hρ hs ζ G J
  have hsum : ‖∑ i : I, wind i‖ ≤ ∑ e, ∑ S, ∑ B, ‖wind ⟨e, S, B⟩‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [I, Fintype.sum_sigma]
  refine hsum.trans ?_
  exact finiteVolumeBBF_selection_defect_sum_le_of_datum_bounds E (Finset.Subset.refl _)
    (fun _ => ENNReal.toReal_nonneg) (fun e S => JetKernelOneStepColorFiber d e.val S)
    (fun e S B i => (jetKernelOneStepDatumOfFiber (by omega) d e.val S B).inputMass V κ' s c i)
    (fun e S => finiteVolumeBBF_bulk_color_partition (by omega) d e.val S V κ' ρ s hV hρ hs)
    w a b hw ha hb hΛ (fun e S B => wind ⟨e, S, B⟩)
    (fun e S B => by simpa only [Nat.add_sub_cancel] using hd e S B)

private theorem winding_factor_eq (fac Q a b c count count' m M Λ : ℝ)
    (hQ : Q ≠ 0) (hc : a * b = c) (hcount : count = count') (hm : M = Q * m) :
    (4 / fac * a * b) / Q * (count * (M * Λ)) =
      4 * Λ / fac * count' * c * m := by
  rw [mul_assoc (4 / fac), hc, hcount, hm]
  field_simp [hQ]
  <;> ring

/-- The finite collection of normalized winding rows obeys the
branched degree count with the same stretched-exponential reserve on
every selection. The input mass spends the extra spatial weight. -/
theorem sourceRGShellBounds_windingChartSum_norm_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist p θ
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r : ℕ} (d : Fin (r + 1) → ℕ) (V : Fin (r + 1) → JetKernel p)
          (ρ : ℝ) (hρ : 0 < ρ) (hs : 0 < s), 0 < cGram →
        (∀ i, (V i).FiniteAt (κ + c) ρ s) →
        ∀ ζ : ℂ, ζ ≠ 0 →
        let α := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δ := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        ‖finiteVolumeBBFWindingChartSum d V Γ τ κ ρ s cGram hρ hs ζ G J‖ ≤
          W * (jetKernelOneStepCountedBranching (fun i => d i + 2) α δ Λ *
            ∏ i, finiteVolumeBBFBulkDegreeMass (V i) (κ + c) ρ s (d i)) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_windingSelected_chart_norm_le D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r d V ρ hρ hs hGram hV ζ hζ α δ W
  have hτ (w : Fin 2) (z : ℤ × ℤ) : ‖τ w z‖ = 1 := by
    rw [show τ w z = finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z from rfl,
      norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  refine finiteVolumeBBFWindingChartSum_norm_le_of_selected d V Γ τ κ (κ + c) ρ s cGram
    hρ hs ζ G J hV W α δ Λ hW (by dsimp [α]; positivity) (by dsimp [δ]; positivity) hΛ ?_
  intro E S col datum
  let pin : Fin datum.external :=
    ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le datum.nonconstant)⟩
  obtain ⟨root, pivot, hpin⟩ := datum.retained_pivot_exists pin
  let V' := datum.liftedInput V τ ρ s
  let C (i : Fin (r + 1)) : ℂ := ((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ) : ℂ)
  let mass (i : Fin (r + 1)) := datum.inputMass V (κ + c) s C i
  let M (i : Fin (r + 1)) := ((datum.family.words i).length.factorial : ℝ) * mass i
  have hinput (i : Fin (r + 1)) :=
    datum.liftedInput_mass V τ hτ (κ + c) ρ s hρ hs i (hV i) (pivot i)
  have htrans (i : Fin (r + 1)) (a : Fin (datum.family.words i).length → JetLeg)
      (x : Fin (datum.family.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖V' i a (fun j => x j + t)‖ = ‖V' i a x‖ :=
    congrArg norm (datum.liftedInput_translate V θ ρ s i a x t)
  have hbound := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB Λ hΛ hsum hline datum.nonconstant datum.family root pivot hpin V' M htrans
    (fun i => (hinput i).1) (fun i => le_of_eq (hinput i).2)
    ρ hρ hs hGram ζ hζ datum.external_even
  refine hbound.trans_eq ?_
  have hcap : (fun v => Nat.card {j : Fin datum.pairs ⊕ Fin datum.pairs //
      Sum.elim datum.family.blackVertex datum.family.whiteVertex j = v}) =
        (fun i => d i + 2 - E.val i) := funext datum.capacity
  have hp := datum.fieldCosts_eq α δ
  have hfac : (∏ i, ((datum.family.words i).length.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin datum.pairs ⊕ Fin datum.pairs //
      Sum.elim datum.family.blackVertex datum.family.whiteVertex j = v}))
  let target : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - E.val i))
  have hcEq : count = target :=
    congrArg (fun cap => (Nat.card (JetKernelOneStepAssignedWickTrees cap) : ℝ)) hcap
  have hmEq : (∏ i, M i) = (∏ i, ((datum.family.words i).length.factorial : ℝ)) * ∏ i, mass i :=
    Finset.prod_mul_distrib
  exact congrArg (W * ·) (winding_factor_eq ((r + 1).factorial : ℝ)
    (∏ i, ((datum.family.words i).length.factorial : ℝ))
    (α ^ datum.external) (δ ^ (2 * datum.pairs))
    (∏ i, α ^ (E.val i) * δ ^ (d i + 2 - E.val i))
    count target (∏ i, mass i) (∏ i, M i) (Λ ^ r) hfac hp hcEq hmEq)

end TiltedIsing.Impl.RG
