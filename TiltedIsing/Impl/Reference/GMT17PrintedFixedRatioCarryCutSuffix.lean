-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCut
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedMemory
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Inherited carry descendants at an adjacent pair of receiving cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem carryCut_input_eq_mask (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (cut n : ℕ) :
    let P := printedFixedRatioSchedule D a w z
    let C := printedFixedRatioCenteredCarrySchedule D a w z
    (C.mixed P cut).input (fun l => 1 + (z l : ℂ)) n =
      (printedFixedRatioCarryMaskRoots D a w z (fun l => decide (cut ≤ l)) n).insert
        (preparedParentPrintedQuarticKernel D (n + 1) (w (n + 1))) := by
  dsimp only
  rw [printedFixedRatioCarryCut_eq_mask, PrintedFixedRatioSchedule.input,
    printedFixedRatioCarryMaskSchedule_inherit_eq]
  rfl

/-- The ordered siblings for a negative inherited carry born at shell
`j+2`. The earlier cut is the printed side of this replacement. -/
@[expose] noncomputable def printedFixedRatioCarryCutSides (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) (l : ℕ) :
    Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi) :=
  let P := printedFixedRatioSchedule D a w z
  let C := printedFixedRatioCenteredCarrySchedule D a w z
  let S := C.mixed P (j + 2)
  let T := C.mixed P (j + 3)
  let hS := C.mixed_seed_index_eq P rfl (j + 2)
  let hT := C.mixed_seed_index_eq P rfl (j + 3)
  T.sides S (hT.trans hS.symm) (fun k => 1 + (z k : ℂ)) l

/-- The fast marks of the inherited carry on the original mixed input
to the shell immediately before its birth. -/
@[expose] noncomputable def printedFixedRatioCarryCutSeed (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    Σ I : Type, I → JetKernel chartCellFermi :=
  let P := printedFixedRatioSchedule D a w z
  let S := (printedFixedRatioCenteredCarrySchedule D a w z).mixed P (j + 2)
  let U := S.input (fun k => 1 + (z k : ℂ)) j
  let O := U.contract (P.pair (j + 1))
  ⟨PrintedFastIx U.Ix, fun i =>
    preparedParentInheritedQuarticMark D (j + 2)
      ((O.term (.inr i)).normalize (1 + (z (j + 2) : ℂ)))⟩

private theorem schedule_sides_mass {S T : PrintedFixedRatioSchedule}
    (h : S.seed.Ix = T.seed.Ix) (ζ : ℕ → ℂ) (l : ℕ) (κ b s : ℝ) :
    let R := S.sides T h ζ l
    let A := S.input ζ (l - 1)
    let B := T.input ζ (l - 1)
    (∑' i, wickJoinedNormAt (R.2.1 i) κ b s) +
        (∑' i, wickJoinedNormAt (R.2.2 i) κ b s) =
      (∑' i, wickJoinedNormAt (A.term i) κ b s) +
        (∑' i, wickJoinedNormAt (B.term i) κ b s) := by
  intro R A B
  let e : A.Ix ≃ B.Ix := Equiv.cast (congrArg (fun I : Type => Unit ⊕ I)
    (S.inherit_index_eq T h ζ (l - 1)))
  change _ + (∑' i, wickJoinedNormAt (B.term (e i)) κ b s) = _
  rw [e.tsum_eq (fun i => wickJoinedNormAt (B.term i) κ b s)]
  rfl

private theorem carryCut_input_mass (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (cut n : ℕ) (κ b : ℝ) :
    let P := printedFixedRatioSchedule D a w z
    let C := printedFixedRatioCenteredCarrySchedule D a w z
    let R := (C.mixed P cut).input (fun k => 1 + (z k : ℂ)) n
    let U := (printedFixedRatioCarryMaskRoots D a w z (fun l => decide (cut ≤ l)) n).insert
      (preparedParentPrintedQuarticKernel D (n + 1) (w (n + 1)))
    (∑' i, wickJoinedNormAt (R.term i) κ b (infraredScale D (n + 1))) =
      (∑' i, wickJoinedNormAt (U.term i) κ b (infraredScale D (n + 1))) :=
  congrArg (fun R : KernelRoots chartCellFermi =>
    ∑' i, wickJoinedNormAt (R.term i) κ b (infraredScale D (n + 1)))
    (carryCut_input_eq_mask D a w z cut n)

private theorem carryCut_sides_mass (D : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (j n : ℕ) (κ b x : ℝ)
    (H : ∀ cut : ℕ,
      (∑' i, wickJoinedNormAt
        (((printedFixedRatioCarryMaskRoots D a w z (fun l => decide (cut ≤ l)) n).insert
          (preparedParentPrintedQuarticKernel D (n + 1) (w (n + 1)))).term i)
          κ b (infraredScale D (n + 1))) ≤ ENNReal.ofReal x) :
    let R := printedFixedRatioCarryCutSides D a w z j (n + 1)
    (∑' i, wickJoinedNormAt (R.2.1 i) κ b (infraredScale D (n + 1))) +
      (∑' i, wickJoinedNormAt (R.2.2 i) κ b (infraredScale D (n + 1))) ≤
        ENNReal.ofReal x + ENNReal.ofReal x := by
  let P := printedFixedRatioSchedule D a w z
  let C := printedFixedRatioCenteredCarrySchedule D a w z
  let S := C.mixed P (j + 2)
  let T := C.mixed P (j + 3)
  let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
  let s := infraredScale D (n + 1)
  have h := schedule_sides_mass
    ((C.mixed_seed_index_eq P rfl (j + 3)).trans (C.mixed_seed_index_eq P rfl (j + 2)).symm)
    ζ (n + 1) κ b s
  change _ = (∑' i, wickJoinedNormAt ((T.input ζ (n + 1 - 1)).term i) κ b s) +
    (∑' i, wickJoinedNormAt ((S.input ζ (n + 1 - 1)).term i) κ b s) at h
  exact h.trans_le (add_le_add ((carryCut_input_mass D a w z (j + 3) n κ b).trans_le (H _))
    ((carryCut_input_mass D a w z (j + 2) n κ b).trans_le (H _)))

private theorem carryCutSeed_mass (D : InfraredShellData) :
    ∃ cap A : ℝ, 0 < cap ∧ 0 < A ∧
      ∀ {κ b c₁ cΓ x : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b → 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
      ∀ (a : ℝ) (w z : ℕ → ℝ) (j : ℕ),
        let P := printedFixedRatioSchedule D a w z
        let S := (printedFixedRatioCenteredCarrySchedule D a w z).mixed P (j + 2)
        let U := S.input (fun l => 1 + (z l : ℂ)) j
        let s := infraredScale D (j + 1)
        let t := infraredScale D (j + 2)
        let ζ : ℂ := 1 + (z (j + 2) : ℂ)
        JetKernelTreeShellControl (P.pair (j + 1)) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x →
        let seed := printedFixedRatioCarryCutSeed D a w z j
        let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
        (∀ i, (seed.2 i).IsIrrelevant) ∧
          (∑' i, wickJoinedNormAt (seed.2 i) κ b t) ≤ ENNReal.ofReal ((A * (L + 2)) * x * radius (j + 2)) ∧
          (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b t) = 0 := by
  obtain ⟨cap, A, hcap, hA, H⟩ := inheritedQuarticMark_joinedMass_of_rawMass
  refine ⟨cap, A, hcap, hA, ?_⟩
  intro κ b c₁ cΓ x hκ hk hb hx hsmall a w z j P S U s t ζ hG hz hres hU seed L
  have hne : ζ ≠ 0 := by
    intro he
    rw [he] at hz
    norm_num at hz
  let O := U.contract (P.pair (j + 1))
  let K (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize ζ
  have hK : (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal ((L + 2) * x) :=
    normalizedFast_receivingNorm_le D (j + 1) U (P.pair (j + 1)) hG hκ.le
      (zero_lt_one.trans_le hb) ζ hne hz hres hx hsmall hU
  refine ⟨fun i => @JetKernel.trim_isIrrelevant chartCellSampler _ _ D (j + 2), ?_, ?_⟩
  · exact (H hκ.le hk D (j + 2) (by omega) b hb K (hK.trans_lt ENNReal.ofReal_lt_top)).trans
      ((mul_le_mul_right hK _).trans_eq (by
        rw [← ENNReal.ofReal_mul (by unfold radius; positivity)]
        congr 1
        ring))
  · have hz (i : PrintedFastIx U.Ix) :
        chartHigherDegree (preparedParentInheritedQuarticMark D (j + 2) (K i)) =
          JetKernel.zero chartCellFermi := by
      apply JetKernel.ext_value
      funext n α x
      change (if 4 < n then (preparedParentInheritedQuarticMark D (j + 2) (K i)).value n α x else 0) = 0
      by_cases hn : 4 < n
      · rw [ite_eq_left hn, inheritedQuarticMark_zero_of_four_lt D (j + 2) (K i) n hn α x]
      · rw [ite_eq_right hn]
    change (∑' i, wickJoinedNormAt
      (chartHigherDegree (preparedParentInheritedQuarticMark D (j + 2) (K i))) κ b t) = 0
    simp only [hz]
    simp [wickJoinedNormAt, JetKernel.zero]

/-- Absolute mass of the terminal fast descendants of the negative
inherited carry between the two actual adjacent cuts. The linear
scalar budget and quadratic raw-quartic budget use the same siblings
and the same three-quarter memory. -/
theorem printedFixedRatioCarryCut_suffixReadouts (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (j n : ℕ),
        let k := j + 2
        let l := k + n
        let s := infraredScale D l
        let g := printedFixedRatioReceivingPair D w z
        let ζ (p : ℕ) : ℂ := 1 + (z (p + 1) : ℂ)
        let R := printedFixedRatioCarryCutSides D a w z j
        let seed := printedFixedRatioCarryCutSeed D a w z j
        let M := printedPreparedMixedMarkSuffix D k R g ζ seed n
        let U (i : JetKernelOneStepCanonicalSelfIndex × M.1) :=
          JetKernel.oneStepCanonicalSelf (g l) i.1 (M.2 i.2) |>.normalize 1
        let V := preparedParentMixedBranchTerm (g l) (R l).2.1 (R l).2.2 M.2 1
        ((∑' i, ENNReal.ofReal (((U i).localReadout (s / 2)).magnitude : ℝ)) +
          (∑' i, ENNReal.ofReal (((V i).localReadout (s / 2)).magnitude : ℝ))) ≤
            ENNReal.ofReal (A * η * (radius k * memory (3 / 4) l k)) ∧
        ((∑' i, ENNReal.ofReal ‖((U i).localReadout (s / 2)).quartic‖) +
          (∑' i, ENNReal.ofReal ‖((V i).localReadout (s / 2)).quartic‖)) ≤
            ENNReal.ofReal (Q * η ^ 2 * (radius k * memory (3 / 4) l k)) := by
  obtain ⟨p, c₁, cΓ, hp, hc₁, hcΓ, HP⟩ := printedFixedRatioCarryMaskRoots_joinedMass D
  obtain ⟨q, Z, hq, hZ, HZ⟩ := carryCutSeed_mass D
  obtain ⟨v, hv, HM⟩ := printedPreparedMixedMarkSuffix_highMass_of_seed_and_sides D c₁ cΓ hc₁ hcΓ
  let κ := min p (min q v)
  have hκ : 0 < κ := lt_min hp (lt_min hq hv)
  have hκq : κ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (min_le_left _ _)
  obtain ⟨bM, X₀, B, hbM, hX₀, hB, HM⟩ := HM κ hκ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨bG, hbG, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max bP (max bM bG)
  have hb : 1 ≤ b := hbP.trans (le_max_left _ _)
  obtain ⟨X₁, δ, hX₁, hδ, hδ₉₆, HP⟩ := HP b (le_max_left _ _)
  have HM := HM b ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨C₀, hC₀, HRead⟩ := printedPreparedMixedMark_fastReadouts_le κ hκ
  let X := 2 * X₁
  let ε := min δ (min (X₀ / X) (1 / (1 + (c₁ / cΓ) * X)))
  let lam := c₁ / cΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let F := (Z * (L + 2)) * X₁
  let C := C₀ * b⁻¹ ^ 2
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  have hL : 0 ≤ L := by
    have H := jetKernelOneStep_le_self_constant 0
    norm_num at H
    dsimp only [L]
    positivity
  have hX : 0 < X := by dsimp only [X]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hRes (u : ℂ) (hu : ‖u - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖u‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve _ hu
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at h
    have hbg := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      ((le_max_right bM bG).trans (le_max_right bP (max bM bG)))
    linarith only [h, (mul_le_mul_of_nonneg_left hbg (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  refine ⟨ε, C * (L + 2 * lam * X) * F, C * (L * B + 2 * lam) * X * F,
    lt_min hδ (lt_min (div_pos hX₀ hX) (by positivity)), by positivity, by positivity, ?_⟩
  intro η hη hηε a w z ha hw hz j n k l s g ζ R seed M U V
  have hη₁ : η ≤ 1 := (hηε.trans (min_le_left _ _)).trans (hδ₉₆.trans (by norm_num))
  have hXη : X * η ≤ X₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hX).mp (hηε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hSmall : lam * (X * η) ≤ 1 := by
    have H := (le_div_iff₀ (show 0 < 1 + lam * X by positivity)).mp
      (hηε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [H, hη]
  have hGuard (l : ℕ) : ‖(1 : ℂ) + (z l : ℂ) - 1‖ ≤ 1 / 96 := by
    simpa only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hData := HP η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz
  have hSides (p : ℕ) (hp : 1 ≤ p) :
      Nonempty (JetKernelTreeShellControl (g p) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D p) c₁ cΓ) ∧
      ((∑' i, wickJoinedNormAt ((R p).2.1 i) κ b (infraredScale D p)) +
        (∑' i, wickJoinedNormAt ((R p).2.2 i) κ b (infraredScale D p))) ≤ ENNReal.ofReal (X * η) := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = d + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
    refine ⟨(hData (fun _ => true) d).2, ?_⟩
    have hm := carryCut_sides_mass D a w z j d κ b (X₁ * η)
      (fun cut => (hData (fun l => decide (cut ≤ l)) d).1)
    rw [← ENNReal.ofReal_add (show 0 ≤ X₁ * η by positivity) (by positivity),
      show X₁ * η + X₁ * η = X * η by dsimp only [X]; ring] at hm
    exact hm
  obtain ⟨hInput, ⟨S₀⟩⟩ := hData (fun p => decide (j + 2 ≤ p)) j
  have hSmall₀ : (c₁ / cΓ) * (X₁ * η) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ hlam.le).trans hSmall
    exact mul_le_mul_of_nonneg_right (by dsimp only [X]; linarith only [hX₁]) hη
  have hInput' :
      let P := printedFixedRatioSchedule D a w z
      let S := (printedFixedRatioCenteredCarrySchedule D a w z).mixed P (j + 2)
      let U := S.input (fun l => 1 + (z l : ℂ)) j
      (∑' i, wickJoinedNormAt (U.term i) κ b (infraredScale D (j + 1))) ≤
        ENNReal.ofReal (X₁ * η) := by
    dsimp only
    rw [carryCut_input_eq_mask D a w z (j + 2) j]
    exact hInput
  obtain ⟨hI, hSeed, hHigh⟩ := HZ hκ hκq hb (by positivity : 0 ≤ X₁ * η)
    hSmall₀ a w z j S₀ (hGuard _) (hRes _ (hGuard _)) hInput'
  have hSeed' : (∑' i, wickJoinedNormAt (seed.2 i) κ b (infraredScale D k)) ≤
      ENNReal.ofReal (F * η * radius k) := by
    convert hSeed using 2
    dsimp only [F, k, L]
    ring
  have hHigh' : (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b (infraredScale D k)) ≤
      ENNReal.ofReal 0 := by rw [hHigh, ENNReal.ofReal_zero]
  have hr : 0 ≤ radius k := by unfold radius; positivity
  have hμ : 0 ≤ memory (3 / 4) l k := by unfold memory; positivity
  obtain ⟨hM, hMH⟩ := HM k n R g ζ seed (X * η) (F * η * radius k) 0
    (by positivity) hXη (by positivity) le_rfl hI hSeed' hHigh'
    (fun p _ => ⟨(hSides (k + p) (by omega)).1, hGuard _, (hSides (k + p) (by omega)).2⟩) n le_rfl
  have hMH' : (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b s) ≤
      ENNReal.ofReal (B * (X * η) * (F * η * radius k) * memory (3 / 4) l k) := by
    simpa only [zero_add] using hMH
  obtain ⟨⟨S⟩, hSide⟩ := hSides l (by omega)
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  obtain ⟨hLocal, hQuartic⟩ := HRead S hb 1 hOne (hRes 1 hOne)
    (R l).2.1 (R l).2.2 M.2 (by positivity) (by positivity) (by positivity)
    hSmall hSide hM hMH'
  have hScalar : C * (L * (F * η * radius k * memory (3 / 4) l k) +
      2 * lam * (X * η) * (F * η * radius k * memory (3 / 4) l k)) ≤
        (C * (L + 2 * lam * X) * F) * η * (radius k * memory (3 / 4) l k) := by
    have h := mul_le_mul_of_nonneg_right hη₁
      (show 0 ≤ C * 2 * lam * X * F * η * radius k * memory (3 / 4) l k by positivity)
    nlinarith only [h]
  refine ⟨hLocal.trans (ENNReal.ofReal_le_ofReal hScalar), hQuartic.trans_eq ?_⟩
  congr 1
  change C * (L * (B * (X * η) * (F * η * radius k) * memory (3 / 4) l k) +
      2 * lam * (X * η) * (F * η * radius k * memory (3 / 4) l k)) =
    (C * (L * B + 2 * lam) * X * F) * η ^ 2 * (radius k * memory (3 / 4) l k)
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
