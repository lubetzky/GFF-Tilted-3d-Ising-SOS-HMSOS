-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWindingFields
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedWindingNormalization
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingHistoryMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingNormalization
import Mathlib.Tactic

/-! # The native winding history mass at one torus and one shell

Port of `HmsosFiniteSourceCertificate.vacuumWindingHistoryMassAt`
(`HmsosCanonicalSampledCertifiedVacuumWindingHistory.lean`) to the native seed `T.seed`
on one fixed torus shape `S` and one shell `j`. The proof is the canonical one; the four
certificate fields are replaced by their native counterparts:

* `windingGeometryAt` → the inverse bound `I` (premise `‖T.native⁻¹‖ ≤ I`) and
  `lastMode_outerShell_chartRadius_lt_pi`;
* `windingImagePointAt` → `windingImagePoint_uniform` (shell and point bounds at one
  weight `K`);
* `wideQuotientGramAt` → `windingQuotientGram_uniform` (Gram threshold `cMin`, the common
  cost at `Hs, I, lo`);
* `windingInputBudgetsAt` → `nativeWindingChildProfile_le_of_fixedRows` (hypotheses `hU`,
  `hA`, `hWord`: the source-free input is finite at `κW, ρW`, the native field difference is
  analytic at zero, the native fixed rows are summable).

The canonical size threshold `N₀ E ≤ T.scale` enters through its only use, the closeness of
the source positions relative to the torus (`hClose`, the conclusion of
`hmsosSampledShell_sourcePositions_close_of_size` at `N = S.scale`). All constants are chosen
before the trajectory, `S` and `j`, from the shape bound, the inverse bound `I` and the stop `lo`
(the canonical certificate's floor `C.data.lo`); the shells served are those through the stop.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Dimers Lozenge MeasureTheory
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Native winding history mass, uniform constants.** The canonical bound of one signed
winding cell (principal or long) at a fixed history and source allocation, with the native fixed
rows as marked caps. The Gram threshold `cMin` and the constants `L₀, c₀, factor` depend only on
the shape bound `Hs`, the shell constants `K, c₁, cΓ`, the point constant `Cp` (not even on it),
the profile weights `κW, ρW`, the inverse bound `I` and the stop `lo`; they are chosen before the
trajectory, the torus shape `S` and the shell `j`, and serve every shell through the stop
(`lo ≤ S.scale · s_j`). -/
theorem nativeWindingHistoryMass_le {Hs : ℝ} (hHs : 1 ≤ Hs)
    {K c₁ cΓ κW ρW I lo : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hκW : 0 < κW) (hρW : 0 < ρW) (hI : 1 ≤ I) (hlo : 0 < lo) :
    let bS := (4 * Hs)⁻¹
    ∃ cMin : ℝ, cMin = lastMode_physicalShellGramCost Hs I lo c₁ cΓ ∧ cΓ ≤ cMin ∧
    ∀ cg : ℝ, cMin ≤ cg →
    let Λ := c₁ / cg
    let t := (5 / 4 : ℝ) * (Real.sqrt cg / ρW)
    ∃ L₀ c₀ factor : ℝ, 0 < L₀ ∧ 0 < c₀ ∧ 0 < factor ∧
    ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
      (S : RGTorusShape), rgTorusShapeNorm S ≤ Hs →
      ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (ψ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖ψ z‖ = 1) →
    ∀ (j : ℕ) {Cp ρ : ℝ}, 0 < Cp → 0 < ρ →
      lo ≤ (S.scale : ℝ) * infraredScale T.native.shell j →
      SourceRGShellBounds T.native j K c₁ cΓ (T.shells j) →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
            Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) →
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
        κW ρW (infraredScale T.native.shell j) →
      (∀ (f : ℕ) (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (z : Fin f → ℤ × ℤ),
        AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j A f α z) 0) →
      (∀ {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge),
        2 ≤ f → m ≠ 0 → Summable (T.runningSourceFixedRow j κW mask e)) →
    let s := infraredScale T.native.shell j
    let N : ℝ := S.scale
    let θ := s * ((Cp / cg) * factor) / Λ
    ∀ (E : Finset CoefficientRgEdge),
      (∀ e e' : E, ‖rgIntegerDisplacement
        (selectedPatchFourierCoord e.val.1 - selectedPatchFourierCoord e'.val.1)‖ ≤
          bS * N / (2 * Real.sqrt 2)) →
    let Γ := torusFirstStepModePeriodLattice S
    let τ := finiteVolumeBBFFlavorTwist T.native.shell.p ψ
    ∀ {r m : ℕ} (dat : SourceRGVacuumColorDatum (r + 1))
      (hist : JetKernelOneStepWickHistories dat.family.blackVertex dat.family.whiteVertex)
      (e : Fin (m + 1) → E) (owner : Fin (m + 1) → Fin (r + 1))
      (part : HmsosSampledShellWindingPart),
    let f := fun i => dat.degree i + 2
    let pins := Finset.univ.image owner
    let root := owner 0
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let role := jetKernelOneStepInputRole dat.selection
      (fun i k => jetKernelOneStepColorRepresentative (dat.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let atom := hmsosSampledShell_seedWindingTaylorHistory Γ T.native T.shells T.prescription
      T.compensated T.seed τ j ρ cg dat hist (Subtype.val ∘ e) owner
    let cell := match part with
      | .principal => ∑' z : X, atom .principal z ⟨0, rfl, fun _ _ => rfl⟩
      | .long => ∑' z : X × Image, atom .long z.1 z.2
    let label (i : Fin (r + 1)) := (Fintype.equivFin {j : Fin (m + 1) // owner j = i}).symm
    let tuple (i : Fin (r + 1)) (k : Fin (Fintype.card {j : Fin (m + 1) // owner j = i})) :=
      (e (label i k).val).val
    let cap (i : Fin (r + 1)) :=
      let mask := jetKernelOneStepWordColorMask (dat.color i)
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      if i ∈ pins then
        (∑' z, T.runningSourceFixedRow j κW mask (tuple i) z) / ((f i).factorial : ℝ)
      else (U.maskedDegreeNorm κW s (dat.degree i) mask).toReal
    let A (i : Fin (r + 1)) := (if i ∈ pins then s⁻¹ else (s ^ 2)⁻¹) *
      ρW ^ (f i) * (Real.sqrt s) ^ (f i) * cap i
    ‖cell‖ ≤
        (L₀ * Real.exp (-c₀ * Real.sqrt (N * s)) * s) *
          (Λ ^ r / ((r + 1).factorial : ℝ)) *
          (∏ i, t ^ (f i)) *
          θ ^ (pins.card - 1) * ∏ i, A i := by
  intro bS
  have hHs₀ : 0 < Hs := zero_lt_one.trans_le hHs
  have hbS : 0 < bS := inv_pos.mpr (by positivity)
  have hbS₁ : bS ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hHs])
  obtain ⟨cMin, hcMinEq, hcMin, hcΓMin, hGramUniform⟩ :=
    windingQuotientGram_uniform hHs hI hlo hc₁ hcΓ
  refine ⟨cMin, hcMinEq, hcΓMin, ?_⟩
  intro cg hcg Λ t
  have hcg₀ : 0 < cg := hcMin.trans_le hcg
  have hcΓcg : cΓ ≤ cg := hcΓMin.trans hcg
  let κ := min κW K / 3
  have hκ : 0 < κ := div_pos (lt_min hκW hK) (by norm_num)
  obtain ⟨Kp, c, hKp, hc, hcκ, hPrincipal⟩ :=
    hmsosSampledShell_principalLiftHistoryMass_le_of_childProfiles κ I bS lo
      hκ hI hbS hbS₁ hlo
  let a := κ / Real.sqrt (Real.sqrt 2)
  have hRoot : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.2 (Real.sqrt_pos.2 zero_lt_two)
  have ha : 0 < a := div_pos hκ hRoot
  obtain ⟨factor, hFactor, hImageUniform⟩ := windingImagePoint_uniform hHs hlo ha
  let c₀ := c * Real.sqrt (bS / (4 * Real.sqrt 2))
  let L₀ := max (250 * (Kp * c₁ / cg)) 2
  have hL₀ : 0 < L₀ := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _)
  have hc₀ : 0 < c₀ := mul_pos hc (Real.sqrt_pos.mpr (div_pos hbS (by positivity)))
  refine ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, ?_⟩
  intro β x y hb hx w d T S hS hInv ψ hψ j Cp ρ hCp hρ hStop hShell hPoint hU hA hWord s N θ
    E hClose Γ τ r m dat hist e owner part f pins root Image role q n X atom cell label
    tuple cap A
  have hs : 0 < s := div_pos T.native.shell.dStar.property (pow_pos zero_lt_two j)
  have hN₀ : 0 < N := by dsimp only [N]; positivity
  have hShape : rgTorusShapeNorm S ≤ Hs := hS
  have hMargin := lastMode_outerShell_chartRadius_lt_pi T.native
  have hGramAll := hGramUniform S hS T.native hInv j hK.le (T.shells j) hShell hStop
  have hτ (i : Fin 2) (z : ℤ × ℤ) : ‖τ i z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one T.native.shell.p ψ hψ i z
  have hκmin : κ ≤ min κW K / 3 := le_rfl
  have hκW' : κ + c ≤ κW := by
    have := min_le_left κW K
    linarith only [hcκ, this, hκmin, hκ]
  have hκK : κ + c + a * Real.sqrt (Real.sqrt 2) ≤ K := by
    have hEq : a * Real.sqrt (Real.sqrt 2) = κ := div_mul_cancel₀ _ hRoot.ne'
    have := min_le_right κW K
    rw [hEq]
    linarith only [hcκ, this, hκmin, hκ]
  obtain ⟨hκShell, hcShell, hwide, hLiftPoint, hImagePoint⟩ :=
    hImageUniform S hS T.native j hCp.le (T.shells j) hShell hPoint hStop τ hτ cg hcg₀ κ c
      hκ.le hc.le hκK
  let point := (Cp / cg) * factor
  have hpoint₀ : 0 < point := mul_pos (div_pos hCp hcg₀) hFactor
  have hRoot' : root ∈ pins := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let count (i : Fin (r + 1)) := Fintype.card {j : Fin (m + 1) // owner j = i}
  have hCount (i : Fin (r + 1)) : count i ≠ 0 ↔ i ∈ pins := by
    rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
    constructor
    · rintro ⟨⟨j, hj⟩⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    · intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨⟨j, hj⟩⟩
  have hCount₁ (i : Fin (r + 1)) (hi : i ∈ pins) : 0 < count i :=
    Nat.pos_of_ne_zero ((hCount i).2 hi)
  have hCount₀ (i : Fin (r + 1)) (hi : i ∉ pins) : count i = 0 :=
    not_not.mp (mt (hCount i).mp hi)
  let src (i : Fin (r + 1)) (l : Fin (count i)) := selectedPatchFourierCoord (tuple i l).1
  have hSources (v : Fin (r + 1)) (_ : v ∈ pins) (k : Fin (count v)) (l : Fin (count root)) :
      ‖rgIntegerDisplacement (src v k - src root l)‖ ≤ bS * N / (2 * Real.sqrt 2) :=
    hClose (e (label v k).val) (e (label root l).val)
  let pivot (i : Fin (r + 1)) : Fin (dat.family.words i).length := ⟨0, by
    rw [dat.length i]
    omega⟩
  let U (i : Fin (r + 1)) :=
    hmsosSampledShell_seedWindingRescaledChild T.native T.shells T.prescription T.compensated
      T.seed j τ (dat.mask i) (tuple i)
  have hOrdTranslate (i : Fin (r + 1)) (hi : i ∉ pins) (α z t) :
      U i α (fun j => z j + t) = U i α z := by
    have h (m : ℕ) (hm : m = 0) (e : Fin m → CoefficientRgEdge) :
        hmsosSampledShell_seedWindingRescaledChild T.native T.shells T.prescription
            T.compensated T.seed j τ (dat.mask i) e α (fun j => z j + t) =
          hmsosSampledShell_seedWindingRescaledChild T.native T.shells T.prescription
            T.compensated T.seed j τ (dat.mask i) e α z := by
      subst m
      have he : e = (Fin.elim0 : Fin 0 → CoefficientRgEdge) := Subsingleton.elim _ _
      subst e
      exact hmsosSampledShell_seedWindingRescaledChild_empty_translate T.native T.shells
        T.prescription T.compensated T.seed j ψ (dat.mask i) α z t
    exact h (count i) (hCount₀ i hi) (tuple i)
  let Rz (i : Fin (r + 1)) :=
    {z : Fin (dat.family.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
  let profile (i : Fin (r + 1)) (z : Rz i) :=
    hmsosSampledShell_windingChildProfile (κ + c) s (src i) (U i) z.val
  let mass (i : Fin (r + 1)) (z : Rz i) :=
    if i ∈ pins then ∑' x, profile i z x else profile i z 0
  have hProfiles (i : Fin (r + 1)) :
      (i ∈ pins → ∀ z, Summable (profile i z)) ∧
      Summable (mass i) ∧
      (∑' z, mass i z) ≤ ((f i).factorial : ℝ) * cap i := by
    let colorMask := jetKernelOneStepWordColorMask (dat.color i)
    have hl : (dat.family.words i).length = dat.degree i + 2 := dat.length i
    have hMask : (fun α => dat.mask i (α ∘ Fin.cast hl)) = colorMask := by
      funext α
      unfold SourceRGVacuumColorDatum.mask colorMask jetKernelOneStepWordColorMask
      exact propext ((Fin.castOrderIso hl).toEquiv.forall_congr (fun _ => Iff.rfl))
    have hS := T.nativeWindingChildProfile_le_of_fixedRows j (dat.degree i) τ hτ hκW' hκW.le
      hρW hU hl (dat.mask i) (tuple i) (pivot i) (hA _) (fun hh => hWord (dat.mask i) (tuple i) (by rw [hl]; omega) hh)
    have hMassEq (z : Rz i) :
        mass i z = (if count i = 0 then profile i z 0 else ∑' x, profile i z x) := by
      by_cases hi : i ∈ pins
      · simp only [mass, ite_eq_left hi, ite_eq_right ((hCount i).2 hi)]
      · simp only [mass, ite_eq_right hi, ite_eq_left (hCount₀ i hi)]
    have hSum : Summable (mass i) := hS.2.1.congr fun z => (hMassEq z).symm
    refine ⟨fun hi => hS.1 ((hCount i).2 hi), hSum, ?_⟩
    rw [tsum_congr hMassEq]
    by_cases hi : i ∈ pins
    · have hm := (hCount i).2 hi
      have hBound := hS.2.2
      dsimp only [count] at hm
      dsimp only [count] at hBound ⊢
      simp only [ite_eq_right hm] at hBound ⊢
      refine hBound.trans_eq ?_
      have hTransport (n l : ℕ) (hh : n = l)
          (mask : (Fin n → JetLeg) → Prop) (m : ℕ) (e : Fin m → CoefficientRgEdge) :
          (∑' z, T.runningSourceFixedRow j κW mask e z) =
            ∑' z, T.runningSourceFixedRow j κW (fun α => mask (α ∘ Fin.cast hh)) e z := by
        subst l
        rfl
      rw [hTransport _ _ hl (dat.mask i) _ (tuple i), hMask]
      dsimp only [cap]
      rw [ite_eq_left hi, mul_div_cancel₀ _ (by positivity)]
    · have hm := hCount₀ i hi
      dsimp only [count] at hm
      simpa only [ite_eq_left hm, cap, ite_eq_right hi, hMask, colorMask, count, s, f] using hS.2.2
  let M (i : Fin (r + 1)) := ∑' z, mass i z
  have hM (i : Fin (r + 1)) : M i ≤ ((f i).factorial : ℝ) * cap i := (hProfiles i).2.2
  have hM₀ (i : Fin (r + 1)) : 0 ≤ M i := by
    apply tsum_nonneg
    intro z
    dsimp only [mass, profile, hmsosSampledShell_windingChildProfile, jetPositionWeight]
    split_ifs <;> positivity
  let period := lastMode_shellPeriodBasis S
  have hPeriod (u : ℝ × ℝ) : bS * N * momentumNorm u ≤ momentumNorm (period.linear u) :=
    lastMode_shellPeriodBasis_lower S hHs₀ hShape u
  obtain ⟨AX, AY, hGram, hAX, hAY⟩ := hGramAll τ hτ cg hcg
  let normal (z : X × Image) :=
    ‖hmsosSampledShell_seedVacuumNormalizedHistory Γ T.native T.shells T.prescription
      T.compensated T.seed τ j cg dat hist (Subtype.val ∘ e) owner part z.1 z.2‖
  let ε := L₀ * Real.exp (-c₀ * Real.sqrt (N * s))
  let Rdegree : ℝ := (4 / 5 : ℝ) ^ (∑ i, f i)
  have hDegree : (∑ i, f i) = q + q + n :=
    dat.sum_degree_eq.trans (by rw [show n = 0 from dat.vacuum, add_zero])
  have hDegree₀ : 0 < Rdegree := pow_pos (by norm_num) _
  have hDegree₁ : Rdegree ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hSignedRate : -c * Real.sqrt (s * (bS * N / (4 * Real.sqrt 2))) =
      -c₀ * Real.sqrt (N * s) := by
    rw [show s * (bS * N / (4 * Real.sqrt 2)) = (bS / (4 * Real.sqrt 2)) * (N * s) by ring,
      Real.sqrt_mul (by positivity)]
    dsimp only [c₀]
    ring
  let lines := (point ^ (pins.card - 1) * Λ ^ (r - (pins.card - 1))) *
    (s ^ 2) ^ (pins.card - 1)
  have hΛ : 0 < Λ := div_pos hc₁ hcg₀
  have hLines : 0 ≤ lines := by dsimp only [lines]; positivity
  let δ₀ : Image := ⟨0, rfl, fun _ _ => rfl⟩
  have hWeight (z : Fin n → Q[Γ]) : finiteVolumeJetBBFPositionWeight Γ κ s z = 1 := by
    have h0 : n = 0 := dat.vacuum
    have : IsEmpty (Fin n) := by rw [h0]; infer_instance
    simp [finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter]
  have hBoth : Summable normal ∧ Rdegree * (s ^ 2) ^ r * (∑' z, normal z) ≤
      ε * (lines * ∏ i, M i) := by
    cases part with
    | principal =>
      let base (z : X) := ‖hmsosSampledShell_seedVacuumNormalizedHistory Γ T.native T.shells
        T.prescription T.compensated T.seed τ j cg dat hist (Subtype.val ∘ e) owner
        .principal z δ₀‖
      have hBase (z : X × Image) : normal z = if z.2 = δ₀ then base z.1 else 0 := by
        by_cases hd : z.2 = δ₀
        · simp only [normal, base, hd, ite_true]
        · have hz : z.2.val ≠ 0 := fun hz => hd (Subtype.ext hz)
          simp only [normal, hmsosSampledShell_seedVacuumNormalizedHistory,
            ite_eq_right hz, norm_zero, ite_eq_right hd]
      have hP := hPrincipal T.native hInv Γ period N hN₀ hPeriod τ hτ j c₁ cΓ cg point
        (T.shells j) (hMargin j) hκShell hwide hcg₀ hcΓcg hpoint₀ hStop AX AY
        hGram hAX hAY (fun l m z => by
          simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using hLiftPoint l m z)
        dat.family hist pivot pins root hRoot' count src U hCount₀
        (fun i hi α z t => congrArg norm (hOrdTranslate i hi α z t))
        (fun i z => (hProfiles i.val).1 i.property z) (fun i => (hProfiles i).2.1)
      have hP' : Summable (fun z : X => Rdegree * base z) ∧
          (s ^ 2) ^ r * (∑' z : X, Rdegree * base z) ≤ ε * (∏ i, M i) * lines := by
        dsimp only [ε]
        rw [← hSignedRate]
        have hWeight' (z : Fin n → Q[Γ]) : finiteVolumeJetBBFPositionWeight Γ κ s z = 1 :=
          hWeight z
        simpa only [base, hmsosSampledShell_seedVacuumNormalizedHistory, δ₀, ite_true, hWeight',
          Subtype.coe_mk, Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero, Rdegree, hDegree,
          U, tuple, label, count, X, Image, pins, root, s, lines, L₀, mul_assoc, Λ, M,
          mass, profile, Rz, Function.comp_apply, mul_one] using hP
      have hS : Summable base := (summable_mul_left_iff hDegree₀.ne').mp hP'.1
      let Set₀ : Set (X × Image) := {v | v.2 = δ₀}
      let eqv : X ≃ Set₀ :=
        ⟨fun z => ⟨(z, δ₀), rfl⟩, fun z => z.val.1, fun _ => rfl,
          fun z => Subtype.ext (Prod.ext rfl z.property.symm)⟩
      have hS' : Summable (fun z : Set₀ => normal z.val) :=
        eqv.summable_iff.mp (by
          simpa only [eqv, base, Equiv.coe_fn_mk, Function.comp_def] using
            (show Summable (fun z : X => normal (z, δ₀)) from hS))
      have hSupport : Function.support normal ⊆ Set₀ := by
        intro z hz
        by_contra hne
        exact hz (by rw [hBase, ite_eq_right (show z.2 ≠ δ₀ from hne)])
      have hFull : Summable normal := by
        have hInd := (summable_subtype_iff_indicator (s := Set₀) (f := normal)).mp hS'
        refine hInd.congr (fun z => ?_)
        by_cases hz : z ∈ Set₀
        · exact Set.indicator_of_mem hz _
        · rw [Set.indicator_of_notMem hz, hBase, ite_eq_right (show z.2 ≠ δ₀ from hz)]
      have hTotal : (∑' z, normal z) = ∑' z : X, base z := by
        rw [← tsum_subtype_eq_of_support_subset hSupport]
        exact (eqv.tsum_eq (fun z : Set₀ => normal z.val)).symm
      refine ⟨hFull, ?_⟩
      rw [hTotal]
      rw [tsum_mul_left] at hP'
      convert hP'.2 using 1 <;> ring
    | long =>
      have hL := hmsosSampledShell_longLiftHistoryMass_le_of_childProfiles Γ period hbS.le
        hN₀.le hκ.le hc.le hPeriod T.native j c₁ cΓ cg point hcg₀ hpoint₀ τ hτ (T.shells j)
        hcShell hwide hImagePoint dat.family hist pivot pins root hRoot' count src hCount₁
        hCount₀ hSources AX AY hAX hAY hGram U hOrdTranslate
        (fun i z => (hProfiles i.val).1 i.property z) (fun i => (hProfiles i).2.1)
      have hIf (p : Prop) [Decidable p] (a : ℂ) :
          ‖(if p then a else 0)‖ = if p then ‖a‖ else 0 := by
        by_cases hp : p <;> simp [hp]
      have hWeight' (z : Fin n → Q[Γ]) : finiteVolumeJetBBFPositionWeight Γ κ s z = 1 :=
        hWeight z
      have hL' : Summable normal ∧ (s ^ 2) ^ r * (∑' z, normal z) ≤
          Real.exp (-c * Real.sqrt (s * (bS * N / (2 * Real.sqrt 2)))) *
            (∏ i, M i) * lines := by
        simpa only [normal, hmsosSampledShell_seedVacuumNormalizedHistory, hIf, hWeight', one_mul,
          U, tuple, label, count, X, Image, pins, root, s, lines, Λ, mul_assoc, M, mass,
          profile, Rz, Function.comp_apply] using hL
      have hDist : s * (bS * N / (4 * Real.sqrt 2)) ≤
          s * (bS * N / (2 * Real.sqrt 2)) := by
        gcongr; norm_num
      have hExp : Real.exp (-c * Real.sqrt (s * (bS * N / (2 * Real.sqrt 2)))) ≤ ε := by
        calc
          _ ≤ Real.exp (-c * Real.sqrt (s * (bS * N / (4 * Real.sqrt 2)))) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hDist) (neg_nonpos.mpr hc.le))
          _ ≤ ε := by
            dsimp only [ε]
            rw [hSignedRate]
            exact le_mul_of_one_le_left (Real.exp_nonneg _)
              ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
      refine ⟨hL'.1, ?_⟩
      rw [mul_assoc]
      calc
        _ ≤ (s ^ 2) ^ r * (∑' z, normal z) :=
          mul_le_of_le_one_left
            (mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)) hDegree₁
        _ ≤ _ := hL'.2
        _ ≤ _ := by
          rw [mul_assoc, mul_comm lines (∏ i, M i)]
          exact mul_le_mul_of_nonneg_right hExp
            (mul_nonneg (Finset.prod_nonneg fun i _ => hM₀ i) hLines)
  let Fc := ((cg * s) ^ q / ((r + 1).factorial : ℝ)) * ∏ i, ((f i).factorial : ℝ)⁻¹
  have hAtom (z δ) (hδ : part = .principal → δ.val = 0) :
      ‖atom part z δ‖ = Fc * normal (z, δ) :=
    hmsosSampledShell_seedWindingHistory_norm_eq Γ T.native T.shells T.prescription
      T.compensated T.seed τ j hρ hcg₀ dat hist (Subtype.val ∘ e) owner part z δ hδ
  have hCell : ‖cell‖ ≤ Fc * ∑' z, normal z := by
    cases part with
    | principal =>
      have hInject : Function.Injective (fun z : X => (z, δ₀)) :=
        fun _ _ he => congrArg Prod.fst he
      have hS : Summable (fun z : X => ‖atom .principal z δ₀‖) :=
        ((hBoth.1.comp_injective hInject).mul_left Fc).congr
          (fun z => (hAtom z δ₀ (fun _ => rfl)).symm)
      refine (norm_tsum_le_tsum_norm hS).trans ?_
      calc
        _ = Fc * ∑' z : X, normal (z, δ₀) := by
          simp only [hAtom _ δ₀ (fun _ => rfl), tsum_mul_left]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((hBoth.1.comp_injective hInject).tsum_le_tsum_of_inj _ hInject
            (fun z _ => (show 0 ≤ normal z from norm_nonneg _)) (fun _ => le_rfl) hBoth.1)
          (by dsimp only [Fc]; positivity)
    | long =>
      have he (z : X × Image) : ‖atom .long z.1 z.2‖ = Fc * normal z :=
        hAtom z.1 z.2 (fun h => HmsosSampledShellWindingPart.noConfusion h)
      have hS : Summable (fun z : X × Image => ‖atom .long z.1 z.2‖) :=
        (hBoth.1.mul_left Fc).congr (fun z => (he z).symm)
      refine (norm_tsum_le_tsum_norm hS).trans_eq ?_
      simp only [he, tsum_mul_left]
  have hDeg : (∑ i, f i) = q + q := dat.sum_degree_eq
  have hf : (∑ i, f i) = 2 * q + 2 * 0 := hDeg.trans (by omega)
  have hq : r ≤ q := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (r + 1))))
      (f := fun _ => 2) (g := f) (fun i _ => Nat.le_add_left 2 (dat.degree i))
    have hSum : (∑ _ : Fin (r + 1), (2 : ℕ)) = 2 * (r + 1) := by simp [Nat.mul_comm]
    rw [hSum, hDeg] at h
    omega
  let fact (i : Fin (r + 1)) := ((f i).factorial : ℝ)⁻¹
  have hHalf' := hmsosSampledShell_windingHalfScale_le_of_pointCosts (k := 0)
    f (fun _ => 0) hf (by simp) (fun _ => Nat.zero_le _) hq pins ⟨root, hRoot'⟩
    (ρOut := ρ) hρ.le hρW hs hcg₀ (ζ := 1) one_ne_zero hΛ
    M (∑' z, normal z) hBoth.2
  have hOne : (s / 2) ^ 2 * (s / 2) ^ (-(2 : ℝ)) = 1 := by
    rw [Real.rpow_neg (half_pos hs).le, Real.rpow_two]
    exact mul_inv_cancel₀ (pow_ne_zero _ (half_pos hs).ne')
  simp only [Nat.mul_zero, Nat.cast_zero, zero_div, zero_sub, pow_zero, norm_one, one_mul,
    mul_one, Nat.sub_zero, norm_inv, Complex.norm_natCast] at hHalf'
  rw [← mul_assoc ((s / 2) ^ 2), hOne, one_mul] at hHalf'
  have hNorm' : Fc * (∑' z, normal z) =
      (((r + 1).factorial : ℝ)⁻¹ * ((cg * s) ^ q * (∑' z, normal z))) * ∏ i, fact i := by
    dsimp only [Fc, fact]
    ring
  refine hCell.trans (hNorm'.trans_le ?_)
  refine (mul_le_mul_of_nonneg_right hHalf'
    (Finset.prod_nonneg fun i _ => by dsimp only [fact]; positivity)).trans ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hε : 0 ≤ ε := mul_nonneg hL₀.le (Real.exp_nonneg _)
  have ht₀ : 0 ≤ t := mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) hρW.le)
  have hθ : 0 ≤ s * point / Λ := div_nonneg (mul_nonneg hs.le hpoint₀.le) hΛ.le
  have hPref : 0 ≤ (ε * s * (Λ ^ r / ((r + 1).factorial : ℝ)) * ∏ i, t ^ f i) *
      (s * point / Λ) ^ (pins.card - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε hs.le)
      (div_nonneg (pow_nonneg hΛ.le _) (by positivity)))
      (Finset.prod_nonneg fun _ _ => pow_nonneg ht₀ _)) (pow_nonneg hθ _)
  refine (mul_le_mul_of_nonneg_left ?_ hPref).trans_eq (by rfl)
  let coeff (i : Fin (r + 1)) :=
    (if i ∈ pins then s⁻¹ else (s ^ 2)⁻¹) * (ρW ^ f i * Real.sqrt s ^ f i)
  have hCoeff (i : Fin (r + 1)) : 0 ≤ coeff i := by
    unfold coeff
    exact mul_nonneg (by split_ifs <;> positivity)
      (mul_nonneg (pow_nonneg hρW.le _) (pow_nonneg (Real.sqrt_nonneg _) _))
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (mul_nonneg (hCoeff i) (hM₀ i))
      (by dsimp only [fact]; positivity)
  · intro i _
    calc
      (coeff i * M i) * fact i = coeff i * (M i / ((f i).factorial : ℝ)) := by
        dsimp only [fact]
        ring
      _ ≤ coeff i * cap i := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (show (0 : ℝ) < (f i).factorial by positivity)).mpr
          ((hM i).trans_eq (mul_comm _ _))) (hCoeff i)
      _ = A i := by dsimp only [coeff, A]; ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

