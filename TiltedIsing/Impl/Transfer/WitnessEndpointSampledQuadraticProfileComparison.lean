-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSectorLabelSum
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfileCoordinates
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfile
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfilePhase
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfileTransport
import Mathlib.Tactic

/-! # The displacement estimate on actual sampled retained choices -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The norm sum of the phase-corrected retained defects is the norm sum
in the complete occurrence coordinates. -/
private theorem retainedQuadraticProfile_defect_norm_sum_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (shell : Fin 2 → (ℝ × ℝ) → ℂ) :
    ∀ {r m dmax : ℕ} (f : Fin (r + 1) → Fin (2 * dmax))
        (hf : ∀ i, Even ((f i).val + 2))
        (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
        (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
        (profile : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool),
      let g i := (f i).val + 2
      let role := jetKernelOneStepInputRole S (fun i k => jetKernelOneStepColorRepresentative (profile i k))
      let k := firstTreeRoleCount role .external
      let q := firstTreeRoleCount role .fastBlack
      ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
      let datum : JetKernelOneStepColorDatum (r + 1) :=
        ⟨by omega, fun i => (f i).val, e.val, S, profile, hb, hk.ge, hf⟩
      let a := datum.family
      let n i := (a.words i).length
      let ext (i : Fin 2) := Fin.natAdd (q + q) (Fin.cast hk.symm i)
      ∀ (root : Fin (r + 1)) (anchor : Q[Γ])
        (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      let Word i := Fin (n i) → JetLeg
      let Row i := Fin (n i) → Unit × Q[Γ]
      ∀ (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ),
      let index (i : Fin (r + 1)) (L : Word i) (x : Row i) : FiniteVolumeBBFSiteWordIndex Γ dmax :=
        ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
          (fun j => (L (Fin.cast (datum.length i).symm j), (x (Fin.cast (datum.length i).symm j)).2))⟩
      let coef i (L : Word i) (x : Row i) :=
        if i = root then mark (index i L x) else c (index i L x)
      ∀ (lift : Word root → Row root → Fin (n root) → ℤ × ℤ),
      ∀ (t : ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ),
      let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
      let matrix := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ shell (site i) (site l)
      let term (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
        (y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
        topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
          (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
          c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ dmax (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩))
      let Profile := {y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = profile}
      let coords := witnessEndpointSampledProfileRowsEquiv datum Q[Γ]
      let originalWeight (y : Profile) :=
        ∏ i, let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
          ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val i)⟩
        if i = root then mark p else c p
      let collapsed (y : Profile) (i : Fin (r + 1)) (j : Fin (g i)) :=
        ((y.val i j).1, if i = root then anchor else (y.val i j).2)
      let phase (y : Profile) :=
        ∏ j : Fin (g root),
          let L := (y.val root j).1
          let v := lift (fun u => (coords y).1.val ((a.words root).get u)) ((coords y).2 root)
            (Fin.cast (datum.length root).symm j)
          if L.1.val % 2 = 0 then (τ (infraredLabelFlavor L.1) v)⁻¹ else τ (infraredLabelFlavor L.1) v
      let b (i : Fin q) := Fin.castAdd k (Fin.castAdd q i)
      let w (i : Fin q) := Fin.castAdd k (Fin.natAdd q i)
      let Label := Fin (q + q + k) → JetLeg
      let Rows := (i : Fin (r + 1)) → Row i
      let word (L : Label) (i : Fin (r + 1)) : Word i := fun u => L ((a.words i).get u)
      let pos (x : Rows) (u : Fin (q + q + k)) := (x (a.owner u) (a.wordSlot u)).2
      let base (x : Rows) (u : Fin (q + q + k)) := if a.owner u = root then anchor else pos x u
      let shift (L : Label) (x : Rows) (u : Fin (q + q + k)) :=
        if h : a.owner u = root then lift (word L root) (x root) (Fin.cast (congrArg n h) (a.wordSlot u))
        else 0
      let phase' (L : Label) (x : Rows) :=
        ∏ u : Fin (q + q + k), if (L u).1.val % 2 = 0 then
          (τ (infraredLabelFlavor (L u).1) (shift L x u))⁻¹ else τ (infraredLabelFlavor (L u).1) (shift L x u)
      let pair (l m : JetLeg × Q[Γ]) := finiteVolumeBBFGridPairing Γ τ shell
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)
      let signed (L : Label) (v : Fin (q + q + k) → Q[Γ]) :=
        renormalizedVertexCumulant a (fun i l => pair (L (b i), v (b i)) (L (w l), v (w l))) *
          witnessEndpointSampledOrderedPair Γ τ p₀ p₁ (fun i : Fin 2 => (L (ext i), v (ext i)))
      let F (L : Label) (x : Rows) :=
        (∏ i, coef i (word L i) (x i)) * (t ^ 2 * signed L (pos x)) -
          (∏ i, coef i (word L i) (x i)) * (t ^ 2 * ((phase' L x)⁻¹ * signed L (base x)))
      (∑ y : Profile, ‖term c mark y.val -
        originalWeight y * ((phase y)⁻¹ * term (fun _ => 1) (fun _ => 1) (collapsed y))‖) =
        ∑ L ∈ Finset.univ.filter (fun L : Label => ∀ i,
          (fun j => decide (((word L i) j).1.val % 2 = 0)) =
            fun j => profile i (Fin.cast (datum.length i) j)), ∑ x, ‖F L x‖ := by
  intro r m dmax f hf e S profile g role k q hk hb datum a n ext
    root anchor p₀ p₁ Word Row c mark index coef lift t site idx matrix term Profile
    coords originalWeight collapsed phase b w Label Rows word pos base shift phase' pair signed F
  refine Eq.trans ?_ (witnessEndpoint_sampledProfile_sum datum (fun L x => ‖F L x‖))
  refine Finset.sum_congr rfl (fun y _ => congrArg (norm : ℂ → ℝ) ?_)
  have hn (i : Fin (r + 1)) : n i = g i := datum.length i
  let slot := jetKernelOneStepInputEnum g
  let σ := firstTreeBalancedRoleEnum role hb
  let original (j : Fin (q + q + k)) := slot.symm (σ j)
  let L := (coords y).1.val
  let x := (coords y).2
  have hslot (u : Fin (q + q + k)) : original u =
      ⟨a.owner u, Fin.cast (hn (a.owner u)) (a.wordSlot u)⟩ :=
    witnessEndpoint_sampledProfile_slot datum u
  have hOcc (u : Fin (q + q + k)) :
      (L u, pos x u) = y.val (original u).1 (original u).2 :=
    witnessEndpoint_sampledProfile_occurrence datum Q[Γ] y u
  have hPos (u : Fin (q + q + k)) : (L u, base x u) = collapsed y (original u).1 (original u).2 := by
    have ho := congrArg Sigma.fst (hslot u)
    apply Prod.ext
    · change L u = (y.val (original u).1 (original u).2).1
      have hFirst := congrArg (fun p : JetLeg × Q[Γ] => p.1) (hOcc u)
      exact hFirst
    · change (if a.owner u = root then anchor else pos x u) =
        if (original u).1 = root then anchor else (y.val (original u).1 (original u).2).2
      have hSame : (original u).1 = root ↔ a.owner u = root :=
        Iff.of_eq (congrArg (· = root) ho)
      have hSite := congrArg (fun p : JetLeg × Q[Γ] => p.2) (hOcc u)
      by_cases hr : a.owner u = root
      · rw [ite_eq_left hr, ite_eq_left (hSame.mpr hr)]
      · rw [ite_eq_right hr, ite_eq_right (hSame.not.mpr hr)]
        exact hSite
  let jump (u : Fin (q + q + k)) :=
    if h : (original u).1 = root then
      lift (word L root) (x root)
        (Fin.cast (hn root).symm (Fin.cast (congrArg g h) (original u).2))
    else 0
  let occurrencePhase := ∏ j : Fin (q + q + k),
    let label := (y.val (original j).1 (original j).2).1
    if label.1.val % 2 = 0 then (τ (infraredLabelFlavor label.1) (jump j))⁻¹
    else τ (infraredLabelFlavor label.1) (jump j)
  have hOrder : occurrencePhase = phase y :=
    witnessEndpoint_sampledQuadraticPhase_eq_markedWord g (σ.trans slot.symm) root τ
      (fun i j => (y.val i j).1) (fun j => lift (word L root) (x root) (Fin.cast (hn root).symm j))
  have hJump (u : Fin (q + q + k)) : jump u = shift L x u := by
    let liftAt (v : JetKernelOneStepInputSlots g) :=
      if h : v.1 = root then lift (word L root) (x root)
        (Fin.cast (hn root).symm (Fin.cast (congrArg g h) v.2)) else 0
    change liftAt (original u) = _
    rw [hslot]
    dsimp only [liftAt, shift]
    split_ifs <;> rfl
  have hOccurrence : occurrencePhase = phase' L x := by
    apply Finset.prod_congr rfl
    intro u _
    dsimp only [occurrencePhase, phase']
    rw [← congrArg Prod.fst (hOcc u), hJump]
  have hPhase : phase y = phase' L x := hOrder.symm.trans hOccurrence
  have hWeight : originalWeight y = ∏ i, coef i (word L i) (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    have hRow (u : Fin (g i)) :
        (word L i (Fin.cast (hn i).symm u), (x i (Fin.cast (hn i).symm u)).2) = y.val i u := by
      have hcoord := witnessEndpoint_sampledProfileRowsEquiv_apply datum Q[Γ] y i (Fin.cast (hn i).symm u)
      simpa only [coords, L, x, word, Fin.cast_cast, Fin.cast_eq_self] using hcoord
    have hindex : index i (word L i) (x i) = ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val i)⟩ :=
      congrArg (fun v : Fin (g i) → JetLeg × Q[Γ] =>
        (⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm v⟩ : FiniteVolumeBBFSiteWordIndex Γ dmax))
        (funext hRow)
    simp only [coef, hindex]
  have hcPair (l m : JetLeg × Q[Γ]) : matrix (idx l) (idx m) = pair l m := by
    simp only [matrix, Matrix.of_apply, idx, Equiv.apply_symm_apply, pair]
  have hColor (i : Fin (r + 1)) (u : Fin (g i)) :
      decide ((y.val i u).1.1.val % 2 = 0) = profile i u :=
    congrFun (congrFun y.property i) u
  have hRead := witnessEndpoint_sampledQuadraticChoice_sub_anchor_withPhase_eq Γ τ p₀ p₁ matrix idx idx
    c mark root t f hf e S profile y.val hColor anchor
    (phase y) hk hb
  let sign (z : Fin (q + q + k) → JetLeg × Q[Γ]) :=
    renormalizedVertexCumulant a (matrix.submatrix (fun i => idx (z (b i))) (fun i => idx (z (w i)))) *
      witnessEndpointSampledOrderedPair Γ τ p₀ p₁ (fun i => z (ext i))
  have hSign (v : Fin (q + q + k) → Q[Γ]) : sign (fun u => (L u, v u)) = signed L v := by
    have hMat : matrix.submatrix (fun i => idx (L (b i), v (b i))) (fun i => idx (L (w i), v (w i))) =
        (fun i l => pair (L (b i), v (b i)) (L (w l), v (w l)) : Matrix (Fin q) (Fin q) ℂ) :=
      Matrix.ext (fun i l => hcPair (L (b i), v (b i)) (L (w l), v (w l)))
    dsimp only [sign, signed]
    rw [hMat]
  let zOld (u : Fin (q + q + k)) := y.val (original u).1 (original u).2
  let zNew (u : Fin (q + q + k)) := collapsed y (original u).1 (original u).2
  change term c mark y.val - originalWeight y *
      ((phase y)⁻¹ * term (fun _ => 1) (fun _ => 1) (collapsed y)) =
    originalWeight y * (t ^ 2 * sign zOld) -
      originalWeight y * (t ^ 2 * ((phase y)⁻¹ * sign zNew)) at hRead
  have hOld : zOld = fun u => (L u, pos x u) := funext (fun u => (hOcc u).symm)
  have hNew : zNew = fun u => (L u, base x u) := funext (fun u => (hPos u).symm)
  have hOldSign := (congrArg sign hOld).trans (hSign (pos x))
  have hNewSign := (congrArg sign hNew).trans (hSign (base x))
  have hDefect {m m' v v' w w' p p' : ℂ} (hm : m = m') (hv : v = v')
      (hw : w = w') (hp : p = p') :
      m * (t ^ 2 * v) - m * (t ^ 2 * (p⁻¹ * w)) =
        m' * (t ^ 2 * v') - m' * (t ^ 2 * (p'⁻¹ * w')) := by rw [hm, hv, hw, hp]
  exact hRead.trans (hDefect hWeight hOldSign hNewSign hPhase)

set_option backward.isDefEq.respectTransparency false in
private theorem retainedQuadraticProfile_occurrence_le_of_shellBudget
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (H lo Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 1 ≤ Imax) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ Imax)
    (hcost : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
      O.FlowIsCausal →
      LastModeSampledF54ShellBudget D O.normalizedShells
        (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
        H lo C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ J : ℕ, lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ j ≤ J,
      let RN := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
      (∀ k ≤ j, |RN.z k| ≤ ε) →
      let Γ := torusFirstStepModePeriodLattice T
      let s := infraredScale D.shell j
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ {r dmax : ℕ} (f : Fin (r + 1) → Fin (2 * dmax))
        (hf : ∀ i, Even ((f i).val + 2))
        (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
        (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
        (profile : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool),
      let g i := (f i).val + 2
      let slot := jetKernelOneStepInputEnum g
      let role := jetKernelOneStepInputRole S (fun i k => jetKernelOneStepColorRepresentative (profile i k))
      let k := firstTreeRoleCount role .external
      let q := firstTreeRoleCount role .fastBlack
      ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
      let datum : JetKernelOneStepColorDatum (r + 1) :=
        ⟨by omega, fun i => (f i).val, e.val, S, profile, hb, hk.ge, hf⟩
      let a := datum.family
      let n i := (a.words i).length
      let σ := firstTreeBalancedRoleEnum role hb
      let original (j : Fin (q + q + k)) := slot.symm (σ j)
      let ext (i : Fin 2) := Fin.natAdd (q + q) (Fin.cast hk.symm i)
      ∀ (order : Equiv.Perm (Fin 2)),
      profile (original (ext (order 0))).1 (original (ext (order 0))).2 = true →
      profile (original (ext (order 1))).1 (original (ext (order 1))).2 = false →
      ∀ (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (n i)) (anchor : Q[Γ])
        (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      let Word i := Fin (n i) → JetLeg
      let Row i := Fin (n i) → Unit × Q[Γ]
      ∀ (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ),
      let index (i : Fin (r + 1)) (L : Word i) (x : Row i) : FiniteVolumeBBFSiteWordIndex Γ dmax :=
        ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
          (fun j => (L (Fin.cast (datum.length i).symm j), (x (Fin.cast (datum.length i).symm j)).2))⟩
      let coef i (L : Word i) (x : Row i) :=
        if i = root then mark (index i L x) else c (index i L x)
      (∀ i, i ≠ root → ∀ L x (z : Q[Γ]),
        ‖coef i L (fun j => ((x j).1, (x j).2 + z))‖ = ‖coef i L x‖) →
      ∀ (lift : Word root → Row root → Fin (n root) → ℤ × ℤ)
        (d : Word root → Row root → ℝ),
      (∀ L x, 0 ≤ d L x) →
      (∀ L x j, ((lift L x j : ℤ × ℤ) : Q[Γ]) = (x j).2 - anchor) →
      (∀ L x j, momentumNorm (rgIntegerDisplacement (lift L x j)) ≤ d L x) →
      let G (L : Word root) (x : Row root) :=
        s * d L x * Real.exp ((C.κ / 16) * Real.sqrt (s * d L x))
      let Mass (i : Fin (r + 1)) (L : Word i) :=
        (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ n i * s ^ (∑ j, (L j).2.order) *
          ∑ x : {x : Row i // i ≠ root → (x (pivot i)).2 = 0},
            ‖coef i L x.val‖ * (if h : i = root then
              G (fun j => L (Fin.cast (congrArg n h.symm) j))
                (fun j => x.val (Fin.cast (congrArg n h.symm) j)) else 1)
      let color (i : Fin (r + 1)) (L : Word i) :=
        (fun j => decide ((L j).1.val % 2 = 0)) = fun j => profile i (Fin.cast (datum.length i) j)
      let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => g i - e.val i)) : ℝ)
      let factor := (s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
        (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (q + q) * trees * K * (g root : ℝ)
      ∀ (t : ℂ),
      let b (i : Fin q) := Fin.castAdd k (Fin.castAdd q i)
      let w (i : Fin q) := Fin.castAdd k (Fin.natAdd q i)
      let Label := Fin (q + q + k) → JetLeg
      let Rows := (i : Fin (r + 1)) → Row i
      let word (L : Label) (i : Fin (r + 1)) : Word i := fun u => L ((a.words i).get u)
      let mask (L : Label) := ∀ i, color i (word L i)
      let pos (x : Rows) (u : Fin (q + q + k)) := (x (a.owner u) (a.wordSlot u)).2
      let base (x : Rows) (u : Fin (q + q + k)) := if a.owner u = root then anchor else pos x u
      let shift (L : Label) (x : Rows) (u : Fin (q + q + k)) :=
        if h : a.owner u = root then lift (word L root) (x root) (Fin.cast (congrArg n h) (a.wordSlot u))
        else 0
      let phase' (L : Label) (x : Rows) :=
        ∏ u : Fin (q + q + k), if (L u).1.val % 2 = 0 then
          (τ (infraredLabelFlavor (L u).1) (shift L x u))⁻¹ else τ (infraredLabelFlavor (L u).1) (shift L x u)
      let pair (l m : JetLeg × Q[Γ]) := finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j)
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)
      let signed (L : Label) (v : Fin (q + q + k) → Q[Γ]) :=
        renormalizedVertexCumulant a (fun i l => pair (L (b i), v (b i)) (L (w l), v (w l))) *
          witnessEndpointSampledOrderedPair Γ τ p₀ p₁ (fun i : Fin 2 => (L (ext i), v (ext i)))
      let F (L : Label) (x : Rows) :=
        (∏ i, coef i (word L i) (x i)) * (t ^ 2 * signed L (pos x)) -
          (∏ i, coef i (word L i) (x i)) * (t ^ 2 * ((phase' L x)⁻¹ * signed L (base x)))
      (∑ L ∈ Finset.univ.filter mask, ∑ x, ‖F L x‖) ≤
        ‖t‖ ^ 2 * (factor * ∏ i, ∑ L ∈ Finset.univ.filter (color i), Mass i L) := by
  obtain ⟨ε, K, hε, hK, bound⟩ := witnessEndpoint_sampledQuadraticProfile_le_of_shellBudget
    D C H lo Imax cPlanar hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r dmax f hf e S profile g slot role k q hk hb
    datum a n σ original ext order hBlack hWhite root pivot anchor p₀ p₁ hp₀ hp₁ Word Row
    c mark index coef hc lift d hd hproj hlift G Mass color trees factor t
    b w Label Rows word mask pos base shift phase' pair signed F
  have hn (i : Fin (r + 1)) : n i = g i := datum.length i
  have heven (i : Fin (r + 1)) : Even (n i) := (congrArg Even (hn i)).mpr (hf i)
  let allowed (L : Label) := ((∀ i, (L (b i)).1.val % 2 = 0) ∧ (∀ i, (L (w i)).1.val % 2 = 1)) ∧
    (L (ext (order 0))).1.val % 2 = 0 ∧ (L (ext (order 1))).1.val % 2 ≠ 0
  let trees' := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
    Nat.card {p : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex p = i})) : ℝ)
  have hTrees : trees' = trees := by
    have hcap : (fun i : Fin (r + 1) =>
      Nat.card {p : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex p = i}) =
      fun i => g i - e.val i := funext datum.capacity
    simp only [trees', trees, hcap]
  let factor' := (s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
    (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (q + q) * trees' * K * (n root : ℝ)
  have h := bound O hO hbgt T hT θ hθ J hstop j hj hz a hk heven root pivot anchor order p₀ p₁ hp₀ hp₁
    (fun i u => profile i (Fin.cast (datum.length i) u)) coef hc lift d hd hproj hlift t
  change (∑ L ∈ Finset.univ.filter (fun L => allowed L ∧ mask L), ∑ x, ‖F L x‖) ≤
    ‖t‖ ^ 2 * (factor' * ∏ i, ∑ L ∈ Finset.univ.filter (color i), Mass i L) at h
  have hMask (L : Label) (hL : mask L) : allowed L := by
    have hFast := witnessEndpoint_sampledProfile_fastColors datum L hL
    have hColor (u : Fin (q + q + k)) :
        decide ((L u).1.val % 2 = 0) = profile (original u).1 (original u).2 := by
      have hslot : original u = ⟨a.owner u, Fin.cast (hn (a.owner u)) (a.wordSlot u)⟩ :=
        witnessEndpoint_sampledProfile_slot datum u
      have h := congrFun (hL (a.owner u)) (a.wordSlot u)
      change decide ((L ((a.words (a.owner u)).get (a.wordSlot u))).1.val % 2 = 0) = _ at h
      have hprofile := congrArg (fun p : JetKernelOneStepInputSlots g => profile p.1 p.2) hslot
      rw [a.get_wordSlot u] at h
      exact h.trans hprofile.symm
    exact ⟨hFast, of_decide_eq_true ((hColor _).trans hBlack), of_decide_eq_false ((hColor _).trans hWhite)⟩
  have hFilter : Finset.univ.filter (fun L => allowed L ∧ mask L) =
      Finset.univ.filter mask := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hm => ⟨hMask L hm, hm⟩⟩
  have hFactor : factor' = factor := by
    dsimp only [factor', factor]
    rw [hn root, hTrees]
  rw [hFilter, hFactor] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Sum the absolute defects for the actual marked
choices at one retained selection and one mixed complete-word colour
profile. The collapsed contraction uses the same coefficient and signed
probes, and the masses on the right are restricted to that profile.
The constants precede the torus, twist, selection and support. -/
theorem witnessEndpoint_sampledActualQuadraticProfile_le_of_shellBudget
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (H lo Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 1 ≤ Imax) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ Imax)
    (hcost : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
      O.FlowIsCausal →
      LastModeSampledF54ShellBudget D O.normalizedShells
        (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
        H lo C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ J : ℕ, lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ j ≤ J,
      let RN := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
      (∀ k ≤ j, |RN.z k| ≤ ε) →
      let Γ := torusFirstStepModePeriodLattice T
      let s := infraredScale D.shell j
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ {r m dmax : ℕ} (f : Fin (r + 1) → Fin (2 * dmax))
        (hf : ∀ i, Even ((f i).val + 2))
        (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
        (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
        (profile : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool),
      let g i := (f i).val + 2
      let slot := jetKernelOneStepInputEnum g
      let role := jetKernelOneStepInputRole S (fun i k => jetKernelOneStepColorRepresentative (profile i k))
      let k := firstTreeRoleCount role .external
      let q := firstTreeRoleCount role .fastBlack
      ∀ (hk : k = 2) (hb : firstTreeRoleCount role .fastWhite = q),
      let datum : JetKernelOneStepColorDatum (r + 1) :=
        ⟨by omega, fun i => (f i).val, e.val, S, profile, hb, hk.ge, hf⟩
      let a := datum.family
      let n i := (a.words i).length
      let σ := firstTreeBalancedRoleEnum role hb
      let original (j : Fin (q + q + k)) := slot.symm (σ j)
      let ext (i : Fin 2) := Fin.natAdd (q + q) (Fin.cast hk.symm i)
      ∀ (order : Equiv.Perm (Fin 2)),
      profile (original (ext (order 0))).1 (original (ext (order 0))).2 = true →
      profile (original (ext (order 1))).1 (original (ext (order 1))).2 = false →
      ∀ (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (n i)) (anchor : Q[Γ])
        (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      let Word i := Fin (n i) → JetLeg
      let Row i := Fin (n i) → Unit × Q[Γ]
      ∀ (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ),
      let index (i : Fin (r + 1)) (L : Word i) (x : Row i) : FiniteVolumeBBFSiteWordIndex Γ dmax :=
        ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
          (fun j => (L (Fin.cast (datum.length i).symm j), (x (Fin.cast (datum.length i).symm j)).2))⟩
      let coef i (L : Word i) (x : Row i) :=
        if i = root then mark (index i L x) else c (index i L x)
      (∀ i, i ≠ root → ∀ L x (z : Q[Γ]),
        ‖coef i L (fun j => ((x j).1, (x j).2 + z))‖ = ‖coef i L x‖) →
      ∀ (lift : Word root → Row root → Fin (n root) → ℤ × ℤ)
        (d : Word root → Row root → ℝ),
      (∀ L x, 0 ≤ d L x) →
      (∀ L x j, ((lift L x j : ℤ × ℤ) : Q[Γ]) = (x j).2 - anchor) →
      (∀ L x j, momentumNorm (rgIntegerDisplacement (lift L x j)) ≤ d L x) →
      let G (L : Word root) (x : Row root) :=
        s * d L x * Real.exp ((C.κ / 16) * Real.sqrt (s * d L x))
      let Mass (i : Fin (r + 1)) (L : Word i) :=
        (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ n i * s ^ (∑ j, (L j).2.order) *
          ∑ x : {x : Row i // i ≠ root → (x (pivot i)).2 = 0},
            ‖coef i L x.val‖ * (if h : i = root then
              G (fun j => L (Fin.cast (congrArg n h.symm) j))
                (fun j => x.val (Fin.cast (congrArg n h.symm) j)) else 1)
      let color (i : Fin (r + 1)) (L : Word i) :=
        (fun j => decide ((L j).1.val % 2 = 0)) = fun j => profile i (Fin.cast (datum.length i) j)
      let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => g i - e.val i)) : ℝ)
      let factor := (s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
        (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (q + q) * trees * K * (g root : ℝ)
      ∀ (t : ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ),
      let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
      let matrix := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j) (site i) (site l)
      let term (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
        (y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
        topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
          (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
          c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ dmax (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩))
      let Profile := {y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = profile}
      let coords := witnessEndpointSampledProfileRowsEquiv datum Q[Γ]
      let originalWeight (y : Profile) :=
        ∏ i, let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
          ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val i)⟩
        if i = root then mark p else c p
      let collapsed (y : Profile) (i : Fin (r + 1)) (j : Fin (g i)) :=
        ((y.val i j).1, if i = root then anchor else (y.val i j).2)
      let phase (y : Profile) :=
        ∏ j : Fin (g root),
          let L := (y.val root j).1
          let v := lift (fun u => (coords y).1.val ((a.words root).get u)) ((coords y).2 root)
            (Fin.cast (datum.length root).symm j)
          if L.1.val % 2 = 0 then (τ (infraredLabelFlavor L.1) v)⁻¹ else τ (infraredLabelFlavor L.1) v
      (∑ y : Profile, ‖term c mark y.val -
        originalWeight y * ((phase y)⁻¹ * term (fun _ => 1) (fun _ => 1) (collapsed y))‖) ≤
        ‖t‖ ^ 2 * (factor * ∏ i, ∑ L ∈ Finset.univ.filter (color i), Mass i L) := by
  obtain ⟨ε, K, hε, hK, bound⟩ := retainedQuadraticProfile_occurrence_le_of_shellBudget
    D C H lo Imax cPlanar hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r m dmax f hf e S profile g slot role k q hk hb
    datum a n σ original ext order hBlack hWhite root pivot anchor p₀ p₁ hp₀ hp₁ Word Row
    c mark index coef hc lift d hd hproj hlift G Mass color trees factor t site idx matrix term Profile
    coords originalWeight collapsed phase
  have hNorm := retainedQuadraticProfile_defect_norm_sum_eq Γ τ (O.normalizedShells j)
    (r := r) (m := m) (dmax := dmax) f hf e S profile hk hb root anchor p₀ p₁ c mark lift t site
  have hBound := bound O hO hbgt T hT θ hθ J hstop j hj hz f hf e S profile hk hb
    order hBlack hWhite root pivot anchor p₀ p₁ hp₀ hp₁ c mark hc lift d hd hproj hlift t
  exact le_trans (le_of_eq hNorm) hBound

end TiltedIsing.Impl.Transfer
