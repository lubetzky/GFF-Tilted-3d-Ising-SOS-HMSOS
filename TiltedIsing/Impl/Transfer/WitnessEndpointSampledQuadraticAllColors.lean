-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfileCounting
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticProfileVanishing
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSelections
import Mathlib.Tactic

/-! # Summing the sampled quadratic defect over all colour profiles -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The anchor-collapsed contraction with the original word coefficients
and the twist phase of the original lifted marked slots. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticAnchorTerm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (root : Fin (r + 1)) (anchor : Q[Γ]) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (lift : Fin ((f root).val + 2) → ℤ × ℤ) : ℂ :=
  let term (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (z : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
      (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
      c mark root ((finiteVolumeBBFSiteWordSelectionEquiv Γ dmax (r + 1)).symm ⟨f, ⟨e, S⟩, z⟩))
  let weight := ∏ i, let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
    ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    if i = root then mark p else c p
  let atAnchor (i : Fin (r + 1)) (j : Fin ((f i).val + 2)) :=
    ((y i j).1, if i = root then anchor else (y i j).2)
  let phase := ∏ j, let L := (y root j).1
    if L.1.val % 2 = 0 then (τ (infraredLabelFlavor L.1) (lift j))⁻¹
    else τ (infraredLabelFlavor L.1) (lift j)
  weight * (phase⁻¹ * term (fun _ => 1) (fun _ => 1) atAnchor)

/-- The degree-two retained contribution minus its value with the marked
word collapsed to its anchor. Both terms retain the same input word
coefficients. The compensating phase is read from the original marked slots,
so it is independent of the retained selection and colour enumeration. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticDefect
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (root : Fin (r + 1)) (anchor : Q[Γ]) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (lift : Fin ((f root).val + 2) → ℤ × ℤ) : ℂ :=
  topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
    (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l) c mark root
    ((finiteVolumeBBFSiteWordSelectionEquiv Γ dmax (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) -
      witnessEndpointSampledQuadraticAnchorTerm Γ τ p₀ p₁ matrix idx c mark root anchor t f e S y lift

/-- The per-word input mass in the quadratic majorant. The ordinary rows
are pinned at their first slot. The marked row keeps its absolute positions
and is weighted by the supplied full-word first moment. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r dmax : ℕ}
    (s ρ : ℝ) (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax)) (root : Fin (r + 1))
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ)
    (i : Fin (r + 1)) (L : Fin ((f i).val + 2) → JetLeg) : ℝ :=
  (s ^ 2)⁻¹ * (ρ * Real.sqrt s) ^ ((f i).val + 2) * s ^ (∑ j, (L j).2.order) *
    ∑ x : {x : Fin ((f i).val + 2) → Unit × Q[Γ] // i ≠ root → (x 0).2 = 0},
      let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
        ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j => (L j, (x.val j).2))⟩
      ‖if i = root then mark p else c p‖ * (if i = root then G p else 1)

theorem witnessEndpoint_sampledQuadraticMass_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r dmax : ℕ}
    {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax)) (root : Fin (r + 1))
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ) (hG : ∀ p, 0 ≤ G p)
    (i : Fin (r + 1)) (L : Fin ((f i).val + 2) → JetLeg) :
    0 ≤ witnessEndpointSampledQuadraticMass Γ s ρ c mark f root G i L := by
  unfold witnessEndpointSampledQuadraticMass
  have h : 0 ≤ ∑ x : {x : Fin ((f i).val + 2) → Unit × Q[Γ] // i ≠ root → (x 0).2 = 0},
      let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
        ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j => (L j, (x.val j).2))⟩
      ‖if i = root then mark p else c p‖ * (if i = root then G p else 1) := by
    apply Finset.sum_nonneg
    intro x _
    dsimp only
    exact mul_nonneg (norm_nonneg _) (by split_ifs <;> simp_all)
  exact mul_nonneg (by positivity) h

/-- The ordinary coefficients have translation-invariant moduli in their
original ordered site-word chart. -/
@[expose] def WitnessEndpointSampledOrdinaryTranslationInvariant
    (Γ : AddSubgroup (ℤ × ℤ)) {dmax : ℕ}
    (c : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ) : Prop :=
  ∀ (n : Fin (2 * dmax)) (y : Fin (n.val + 2) → JetLeg × Q[Γ]) (z : Q[Γ]),
    ‖c ⟨n, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
      (fun j => ((y j).1, (y j).2 + z))⟩‖ =
    ‖c ⟨n, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩‖

private theorem role_eq_of_profile {r : ℕ} {g e : Fin r → ℕ}
    (S : JetKernelOneStepSelections g e)
    (L : (i : Fin r) → Fin (g i) → JetLeg)
    (profile : (i : Fin r) → Fin (g i) → Bool)
    (h : ∀ i j, decide ((L i j).1.val % 2 = 0) = profile i j) :
    jetKernelOneStepInputRole S L =
      jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (profile i j)) := by
  funext j
  unfold jetKernelOneStepInputRole
  dsimp only
  let z := (jetKernelOneStepInputEnum g).symm j
  have hz := h z.1 z.2
  have hcolor : (L z.1 z.2).1.val % 2 = 0 ↔
      (jetKernelOneStepColorRepresentative (profile z.1 z.2)).1.val % 2 = 0 := by
    cases hp : profile z.1 z.2 <;>
      simp [hp, jetKernelOneStepColorRepresentative] at hz ⊢ <;> exact hz
  simp only [z, hcolor]

private theorem profileMass_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r dmax : ℕ}
    (f : Fin (r + 1) → Fin (2 * dmax)) (root : Fin (r + 1))
    (s ρ : ℝ) (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ)
    (profile : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (n : Fin (r + 1) → ℕ) (hLen : ∀ i, n i = (f i).val + 2)
    (pivot : (i : Fin (r + 1)) → Fin (n i)) (hPivot : ∀ i, (pivot i).val = 0) :
    let pack (i : Fin (r + 1)) (L : Fin (n i) → JetLeg)
        (x : Fin (n i) → Unit × Q[Γ]) : FiniteVolumeBBFSiteWordIndex Γ dmax :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
        (fun l => (L (Fin.cast (hLen i).symm l), (x (Fin.cast (hLen i).symm l)).2))⟩
    ∀ i,
      (∑ L ∈ Finset.univ.filter (fun L : Fin (n i) → JetLeg =>
        (fun l => decide ((L l).1.val % 2 = 0)) = fun l => profile i (Fin.cast (hLen i) l)),
        (s ^ 2)⁻¹ * (ρ * Real.sqrt s) ^ n i * s ^ (∑ l, (L l).2.order) *
          ∑ x : {x : Fin (n i) → Unit × Q[Γ] // i ≠ root → (x (pivot i)).2 = 0},
            ‖if i = root then mark (pack i L x.val) else c (pack i L x.val)‖ *
              (if hi : i = root then G (pack root
                (fun l => L (Fin.cast (congrArg n hi.symm) l))
                (fun l => x.val (Fin.cast (congrArg n hi.symm) l))) else 1)) =
      ∑ L : {L : Fin ((f i).val + 2) → JetLeg //
        (fun l => decide ((L l).1.val % 2 = 0)) = profile i},
        witnessEndpointSampledQuadraticMass Γ s ρ c mark f root G i L.val := by
  have hn : n = fun i => (f i).val + 2 := funext hLen
  subst n
  have hp : pivot = fun _ => 0 := funext fun i => Fin.ext (hPivot i)
  subst pivot
  intro pack i
  simp only [Fin.cast_eq_self]
  rw [Finset.sum_subtype (p := fun L : Fin ((f i).val + 2) → JetLeg =>
    (fun l => decide ((L l).1.val % 2 = 0)) = profile i) _ (fun L => by simp)]
  apply Finset.sum_congr rfl
  intro L _
  unfold witnessEndpointSampledQuadraticMass
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : i = root
  · subst i
    simp only [pack, ite_true, dite_true, Fin.cast_eq_self]
  · simp only [pack, ite_eq_right hi, dite_eq_right hi, Fin.cast_eq_self]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. For one retained selection of total degree two,
sum the absolute quadratic displacement defects over all complete input
words. Disjoint colour profiles spend the ordinary and marked word masses
only once. The constants precede the sampled member, torus, twist,
selection and all insertion supports. -/
theorem witnessEndpoint_sampledQuadraticAllColors_le_of_shellBudget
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
        (_hf : ∀ i, Even ((f i).val + 2))
        (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))}),
      let g i := (f i).val + 2
      (∑ i, e.val i) = 2 →
      ∀ (S : JetKernelOneStepSelections g e.val)
        (root : Fin (r + 1)) (anchor : Q[Γ]) (p₀ p₁ : FiniteVolumeBBFGrid Γ),
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₀) ≤ U * s →
      momentumNorm (finiteVolumeBBFGridMomentum Γ τ p₁) ≤ U * s →
      ∀ (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ),
      WitnessEndpointSampledOrdinaryTranslationInvariant Γ c →
      let I := FiniteVolumeBBFSiteWordIndex Γ dmax
      let row (p : I) := finiteVolumeBBFSiteWordCoordinates Γ p.1 p.2
      ∀ (lift : (p : I) → Fin (p.1.val + 2) → ℤ × ℤ) (d : I → ℝ),
      (∀ p, 0 ≤ d p) →
      (∀ p l, (lift p l : Q[Γ]) = (row p l).2 - anchor) →
      (∀ p l, momentumNorm (rgIntegerDisplacement (lift p l)) ≤ d p) →
      let G p := s * d p * Real.exp ((C.κ / 16) * Real.sqrt (s * d p))
      let mass := witnessEndpointSampledQuadraticMass Γ s C.ρ c mark f root G
      ∀ (t : ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ),
      let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
      let matrix := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (O.normalizedShells j) (site i) (site l)
      let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => g i - e.val i)) : ℝ)
      let defect (y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) :=
        witnessEndpointSampledQuadraticDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f e S y
          (lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y root)⟩)
      (∑ y, ‖defect y‖) ≤
        ‖t‖ ^ 2 * ((s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
          (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (∑ i, (g i - e.val i)) *
          trees * K * (g root : ℝ) * ∏ i, ∑ L, mass i L) := by
  obtain ⟨ε, K, hε, hK, bound⟩ :=
    witnessEndpoint_sampledActualQuadraticProfile_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost U hU
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hbgt T hT θ hθ J hstop j hj RN hz Γ s τ r m dmax f hf e g he S root anchor
    p₀ p₁ hp₀ hp₁ c mark hc I row lift d hd hproj hlift G mass t site idx matrix trees defect
  let Profile := (i : Fin (r + 1)) → Fin (g i) → Bool
  let Y := (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]
  let color (y : Y) : Profile := fun i l => decide ((y i l).1.1.val % 2 = 0)
  let colorMass (i : Fin (r + 1)) (b : Fin (g i) → Bool) :=
    ∑ L : {L : Fin (g i) → JetLeg // (fun l => decide ((L l).1.val % 2 = 0)) = b}, mass i L.val
  let A := ‖t‖ ^ 2 * ((s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
    (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (∑ i, (g i - e.val i)) *
    trees * K * (g root : ℝ))
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have hΛ : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hA : 0 ≤ A := by dsimp only [A, trees]; positivity
  have hm (i : Fin (r + 1)) (L : Fin (g i) → JetLeg) : 0 ≤ mass i L :=
    witnessEndpoint_sampledQuadraticMass_nonneg Γ hs hρ c mark f root G (fun p =>
      mul_nonneg (mul_nonneg hs (hd p)) (Real.exp_pos _).le) i L
  have hCM (profile : Profile) : 0 ≤ ∏ i, colorMass i (profile i) :=
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun L _ => hm i L.val
  have hprofile (profile : Profile) :
      (∑ y : {y : Y // color y = profile}, ‖defect y.val‖) ≤ A * ∏ i, colorMass i (profile i) := by
    let slot := jetKernelOneStepInputEnum g
    let role := jetKernelOneStepInputRole S (fun i l => jetKernelOneStepColorRepresentative (profile i l))
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    have hk : k = 2 := (jetKernelOneStepInputRole_external_count S _).trans he
    by_cases hb : firstTreeRoleCount role .fastWhite = q
    · let σ := firstTreeBalancedRoleEnum role hb
      let ext (i : Fin 2) := slot.symm (σ (Fin.natAdd (q + q) (Fin.cast hk.symm i)))
      by_cases hSame : profile (ext 0).1 (ext 0).2 = profile (ext 1).1 (ext 1).2
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ => ?_)) (mul_nonneg hA (hCM profile))
        rw [show defect y.val = 0 by
          let phase := ∏ l : Fin (g root),
            let L := (y.val root l).1
            let v := lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val root)⟩ l
            if L.1.val % 2 = 0 then (τ (infraredLabelFlavor L.1) v)⁻¹
            else τ (infraredLabelFlavor L.1) v
          exact witnessEndpoint_sampledQuadraticChoice_sub_anchor_eq_zero_of_sameColor
            Γ τ p₀ p₁ matrix idx idx c mark root t f hf e S profile y.val
            (fun i l => congrFun (congrFun y.property i) l) anchor phase hk hb hSame, norm_zero]
      · have hOrder : ∃ order : Equiv.Perm (Fin 2),
            profile (ext (order 0)).1 (ext (order 0)).2 = true ∧
            profile (ext (order 1)).1 (ext (order 1)).2 = false := by
          cases h₀ : profile (ext 0).1 (ext 0).2 <;> cases h₁ : profile (ext 1).1 (ext 1).2
          · exact (hSame (h₀.trans h₁.symm)).elim
          · exact ⟨Equiv.swap 0 1, by
              rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
              exact ⟨h₁, h₀⟩⟩
          · exact ⟨Equiv.refl _, h₀, h₁⟩
          · exact (hSame (h₀.trans h₁.symm)).elim
        obtain ⟨order, hBlack, hWhite⟩ := hOrder
        let datum : JetKernelOneStepColorDatum (r + 1) :=
          ⟨by omega, fun i => (f i).val, e.val, S, profile, hb, hk.ge, hf⟩
        let n i := (datum.family.words i).length
        let pivot := datum.pivot
        let pack (i : Fin (r + 1)) (L : Fin (n i) → JetLeg) (x : Fin (n i) → Unit × Q[Γ]) : I :=
          ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm
            (fun l => (L (Fin.cast (datum.length i).symm l), (x (Fin.cast (datum.length i).symm l)).2))⟩
        let lift' (L : Fin (n root) → JetLeg) (x : Fin (n root) → Unit × Q[Γ]) (l : Fin (n root)) :=
          lift (pack root L x) (Fin.cast (datum.length root) l)
        let d' (L : Fin (n root) → JetLeg) (x : Fin (n root) → Unit × Q[Γ]) := d (pack root L x)
        have htrans (i : Fin (r + 1)) (hi : i ≠ root) (L : Fin (n i) → JetLeg)
            (x : Fin (n i) → Unit × Q[Γ]) (z : Q[Γ]) :
            ‖(if i = root then mark else c) (pack i L (fun l => ((x l).1, (x l).2 + z)))‖ =
            ‖(if i = root then mark else c) (pack i L x)‖ := by
          simpa only [ite_eq_right hi, pack] using
            hc (f i) (fun l => (L (Fin.cast (datum.length i).symm l),
              (x (Fin.cast (datum.length i).symm l)).2)) z
        have h := bound O hO hbgt T hT θ hθ J hstop j hj hz f hf e S profile hk hb
          order hBlack hWhite root pivot anchor p₀ p₁ hp₀ hp₁ c mark
          (fun i hi L x z => by simpa only [ite_eq_right hi] using htrans i hi L x z)
          lift' d' (fun L x => hd (pack root L x))
          (fun L x l => by
            simpa only [row, pack, lift', Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
              using hproj (pack root L x) (Fin.cast (datum.length root) l))
          (fun L x l => hlift (pack root L x) (Fin.cast (datum.length root) l)) t site
        let P := {y : Y // color y = profile}
        let E := witnessEndpointSampledProfileRowsEquiv datum Q[Γ]
        let liftAt (y : P) (l : Fin (g root)) :=
          lift' (fun u => (E y).1.val ((datum.family.words root).get u))
            ((E y).2 root) (Fin.cast (datum.length root).symm l)
        have hLift (y : P) (l : Fin (g root)) :
            liftAt y l =
              lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val root)⟩ l := by
          have hw := witnessEndpoint_sampledProfile_siteWordIndex Γ datum f (fun _ => rfl) y root
          simp only [Fin.cast_eq_self] at hw
          dsimp only [liftAt, lift', pack, E]
          simp only [Fin.cast_cast, Fin.cast_eq_self]
          congr 1
        let localMass (i : Fin (r + 1)) (L : Fin (n i) → JetLeg) :=
          (s ^ 2)⁻¹ * (C.ρ * Real.sqrt s) ^ n i * s ^ (∑ l, (L l).2.order) *
            ∑ x : {x : Fin (n i) → Unit × Q[Γ] // i ≠ root → (x (pivot i)).2 = 0},
              ‖if i = root then mark (pack i L x.val) else c (pack i L x.val)‖ *
                (if hi : i = root then
                  s * d' (fun l => L (Fin.cast (congrArg n hi.symm) l))
                    (fun l => x.val (Fin.cast (congrArg n hi.symm) l)) *
                    Real.exp ((C.κ / 16) * Real.sqrt (s *
                      d' (fun l => L (Fin.cast (congrArg n hi.symm) l))
                        (fun l => x.val (Fin.cast (congrArg n hi.symm) l))))
                else 1)
        let color' (i : Fin (r + 1)) (L : Fin (n i) → JetLeg) :=
          (fun l => decide ((L l).1.val % 2 = 0)) = fun l => profile i (Fin.cast (datum.length i) l)
        have hMass (i : Fin (r + 1)) :
            (∑ L ∈ Finset.univ.filter (color' i), localMass i L) = colorMass i (profile i) :=
          profileMass_eq Γ f root s C.ρ c mark G profile n datum.length pivot (fun _ => rfl) i
        have hDefect (y : P) :
            witnessEndpointSampledQuadraticDefect Γ τ p₀ p₁ matrix idx c mark root anchor t f e S y.val
              (liftAt y) = defect y.val := by
          rw [funext (hLift y)]
        change (∑ y : P, ‖witnessEndpointSampledQuadraticDefect Γ τ p₀ p₁ matrix idx c mark
          root anchor t f e S y.val (liftAt y)‖) ≤
          ‖t‖ ^ 2 * ((s / (Fintype.card Q[Γ] : ℝ)) * ((max 1 U) ^ 4 / C.ρ ^ 2) *
            (C.c₁ / C.cΓ) ^ r * (Real.sqrt C.cΓ / C.ρ) ^ (q + q) *
            trees * K * (g root : ℝ) * ∏ i, ∑ L ∈ Finset.univ.filter (color' i), localMass i L) at h
        have hCount : (∑ i, (g i - e.val i)) = q + q :=
          witnessEndpoint_sampledProfile_contractedCount datum
        simp only [hDefect, hMass, ← hCount] at h
        simpa only [A, mul_assoc] using h
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ => ?_)) (mul_nonneg hA (hCM profile))
      rw [show defect y.val = 0 by
        have hr := role_eq_of_profile S (fun i l => (y.val i l).1) profile
          (fun i l => congrFun (congrFun y.property i) l)
        have hn : let role := jetKernelOneStepInputRole S (fun i l => (y.val i l).1)
            firstTreeRoleCount role .fastWhite ≠ firstTreeRoleCount role .fastBlack := by
          dsimp only
          rw [hr]
          exact hb
        unfold defect witnessEndpointSampledQuadraticDefect witnessEndpointSampledQuadraticAnchorTerm
        have h := witnessEndpoint_sampledQuadraticChoice_sub_anchor_eq_zero_of_unbalanced
          Γ matrix idx idx (witnessEndpointSampledPairProbe Γ τ p₀ p₁) c mark root t f e S y.val
          anchor
        let weight := ∏ i, let p : I :=
          ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val i)⟩
          if i = root then mark p else c p
        let phase := ∏ l : Fin (g root),
          let L := (y.val root l).1
          let v := lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val root)⟩ l
          if L.1.val % 2 = 0 then (τ (infraredLabelFlavor L.1) v)⁻¹
          else τ (infraredLabelFlavor L.1) v
        simpa only [mul_assoc] using h (weight * phase⁻¹) hn, norm_zero]
  rw [← Fintype.sum_fiberwise color (fun y => ‖defect y‖)]
  calc
    _ ≤ ∑ profile : Profile, A * ∏ i, colorMass i (profile i) :=
      Finset.sum_le_sum fun profile _ => hprofile profile
    _ ≤ A * ∏ i, ∑ L, mass i L := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hA
      exact witnessEndpoint_sampledQuadraticColorMass_le g mass hm (Finset.univ : Finset Profile)
    _ = _ := by dsimp only [A]; ring

end TiltedIsing.Impl.Transfer
