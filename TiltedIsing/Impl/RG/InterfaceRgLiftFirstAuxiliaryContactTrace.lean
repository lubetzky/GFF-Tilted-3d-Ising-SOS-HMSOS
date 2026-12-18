-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelIncidence
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Interface.InterfaceCarrierFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport

/-! # Contact and signed weights of the copied lift-first normalized blocks -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising.ContourTransferRegion
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff

/-- The contact test on a lifted label carrier counts whether a bond is present
after toggling the changes of a selected subfamily of normalized blocks.
All configurations are read at the offset fixing the common root height. -/
private def auxiliaryAnchoredContactTest {B : Type*} (carrier : Set Bond) (offset : Cube)
    (reference : Cube → Bool) (configuration : B → Cube → Bool) (J : Finset B) : Prop :=
  ∃ q ∈ carrier,
    let b := interfaceTranslateBond (-offset) q
    Xor (IsReferencePlaquette reference b)
      (∃ B ∈ J, Xor (IsReferencePlaquette (configuration B) b) (IsReferencePlaquette reference b))

private theorem liftedCarrier_projects {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (x : U.family.Label (some s)) (p : U.family.Plaquette (some s)) :
    p ∈ U.family.carrier (some s) x ↔
      ∃ q ∈ U.liftedCarrier (some s) x,
        interfaceCylinderPlaquetteProjection (U.sectorEquiv s) q = U.auxiliaryPlaquetteEquiv s p := by
  let S := U.sectorEquiv s
  let F := (U.family.carrier (some s) x).map (U.auxiliaryPlaquetteEquiv s).toEmbedding
  have hconn := interfaceCarrierN_connected U s x
  let q₀ := Classical.choose (U.family.carrier_nonempty (some s) x)
  let root : InterfaceCylinderLiftRoot S F :=
    ⟨InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s q₀), by
      rw [interfaceCylinderPlaquetteProjection_liftOne]
      exact Finset.mem_map_of_mem _ (Classical.choose_spec (U.family.carrier_nonempty (some s) x))⟩
  change _ ↔ ∃ q ∈ interfaceConnectedCarrierLift S F root, _
  constructor
  · intro hp
    exact interfaceConnectedCarrierLift_projects_onto S F hconn root (Finset.mem_map_of_mem _ hp)
  · rintro ⟨q, hq, he⟩
    have hmem : interfaceCylinderPlaquetteProjection S q ∈ F := hq.choose
    rw [he] at hmem
    exact (Finset.mem_map' (U.auxiliaryPlaquetteEquiv s).toEmbedding).mp hmem

private theorem anchoredCarrier_plaquette_iff {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)))) P root) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let k := height - matchingHeight S.planeMatching root.val.1
    ∀ p : U.family.Plaquette (some s), p ∈ U.family.carrier (some s) x.val ↔
      ∃ q ∈ interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        n a b hn M P root height x,
        interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (interfaceTranslateBond (-(k,k,k)) q) =
          U.auxiliaryPlaquetteEquiv s p := by
  intro S s k p
  let K : Cube := (k,k,k)
  let d := Classical.choose x.property
  let v := interfaceAnchoredPeriodTranslation S.planeMatching root.val.1 height d
  have hv : v = K + matchingPeriodHom S.planeMatching d := by
    unfold v interfaceAnchoredPeriodTranslation matchingFaceCube matchingCube K k
    ext <;> simp [Prod.add_def, Prod.sub_def] <;> ring
  have hper : matchingPeriodHom S.planeMatching d ∈ (U.sectorEquiv s).periodLattice := by
    rw [show U.sectorEquiv s = S from U.sectorEquiv.apply_symm_apply S,
      InterfaceMatchingSector.periodLattice_eq_periodHom_range]
    exact ⟨d, rfl⟩
  have project (q : Bond) :
      interfaceCylinderPlaquetteProjection (U.sectorEquiv s)
        (interfaceTranslateBond (-K) (interfaceTranslateBond v q)) =
      interfaceCylinderPlaquetteProjection (U.sectorEquiv s) q := by
    rw [show interfaceTranslateBond (-K) (interfaceTranslateBond v q) =
        interfaceTranslateBond (matchingPeriodHom S.planeMatching d) q by
      rw [hv]
      exact Prod.ext (by dsimp [interfaceTranslateBond]; abel) rfl]
    exact interfaceCylinderPlaquetteProjection_translate _ hper q
  rw [liftedCarrier_projects U s]
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (project q).trans he⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
    exact ⟨q, hq, (project q).symm.trans he⟩

private theorem normalizedContact_eq_anchored {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (x : U.family.Label (some s)) {B : Type*}
    (e : B ↪ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s)) (J : Finset B)
    (carrier : Set Bond) (offset : Cube)
    (hfinite : ∀ B, (auxiliaryInterfacePlaquettes (U.sectorEquiv s) (e B).val.history.interface).Finite)
    (hc : ∀ p : U.family.Plaquette (some s), p ∈ U.family.carrier (some s) x ↔
      ∃ q ∈ carrier, interfaceCylinderPlaquetteProjection (U.sectorEquiv s)
          (interfaceTranslateBond (-offset) q) = U.auxiliaryPlaquetteEquiv s p) :
    auxiliaryLiftFirstNormalizedContact U s x (J.map e) =
      if auxiliaryAnchoredContactTest carrier offset (auxiliaryReference (U.sectorEquiv s))
        (fun B => (e B).val.history.interface) J then 1 else 0 := by
  let S := U.sectorEquiv s
  let φ := auxiliaryReference S
  let ref := interfacePerturbedContactFaces U s φ
  have read (p : U.family.Plaquette (some s)) (q : Bond)
      (hp : interfaceCylinderPlaquetteProjection S q = U.auxiliaryPlaquetteEquiv s p) :
      p ∈ (ref ∆ (J.map e).biUnion (auxiliaryLiftFirstNormalizedBlockChange U s)) ↔
        Xor (IsReferencePlaquette φ q)
          (∃ B ∈ J, Xor (IsReferencePlaquette (e B).val.history.interface q)
            (IsReferencePlaquette φ q)) := by
    have href : p ∈ interfacePerturbedContactFaces U s φ ↔ IsReferencePlaquette φ q := by
      rw [auxiliaryContactFace_equiv_mem U s φ (auxiliaryReference_plaquettes_finite S), ← hp]
      exact auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S) q
    have hblock (B : B) :
        p ∈ interfacePerturbedContactFaces U s (e B).val.history.interface ↔
          IsReferencePlaquette (e B).val.history.interface q := by
      rw [auxiliaryContactFace_equiv_mem U s _ (hfinite B), ← hp]
      exact auxiliaryInterfacePlaquettes_mem_projection_iff (e B).val.history.interfaceAdmissible.1 q
    have href' : p ∈ ref ↔ IsReferencePlaquette φ q := href
    have hdiff (B : B) :
        p ∈ auxiliaryLiftFirstNormalizedBlockChange U s (e B) ↔
          Xor (IsReferencePlaquette (e B).val.history.interface q) (IsReferencePlaquette φ q) := by
      change p ∈ (interfacePerturbedContactFaces U s (e B).val.history.interface ∆ ref) ↔ _
      rw [Finset.mem_symmDiff, hblock B, href']
      rfl
    have hchange : (p ∈ (J.map e).biUnion (auxiliaryLiftFirstNormalizedBlockChange U s)) ↔
        ∃ B ∈ J, Xor (IsReferencePlaquette (e B).val.history.interface q)
          (IsReferencePlaquette φ q) := by
      simp only [Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, hp⟩
        exact ⟨B, hB, (hdiff B).mp hp⟩
      · rintro ⟨B, hB, hp⟩
        exact ⟨e B, ⟨B, hB, rfl⟩, (hdiff B).mpr hp⟩
    rw [Finset.mem_symmDiff, href', hchange]
    rfl
  unfold auxiliaryLiftFirstNormalizedContact
  apply if_congr ?_ rfl rfl
  change (∃ p ∈ (ref ∆ (J.map e).biUnion (auxiliaryLiftFirstNormalizedBlockChange U s)),
    p ∈ U.family.carrier (some s) x) ↔ _
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨q, hq, hproj⟩ := (hc p).mp hx
    exact ⟨q, hq, (read p _ hproj).mp hp⟩
  · rintro ⟨q, hq, htest⟩
    let p := (U.auxiliaryPlaquetteEquiv s).symm
      (interfaceCylinderPlaquetteProjection S (interfaceTranslateBond (-offset) q))
    have hp : interfaceCylinderPlaquetteProjection S (interfaceTranslateBond (-offset) q) =
        U.auxiliaryPlaquetteEquiv s p := (Equiv.apply_symm_apply _ _).symm
    exact ⟨p, (read p _ hp).mpr htest, (hc p).mpr ⟨q, hq, hp⟩⟩

private theorem anchoredCarrier_in_lift {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root)
    (q : Bond) (hq : q ∈ interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv
      U.auxiliaryPlaquetteEquiv n a b hn M P root height x) :
    IsWBond (P.liftComponent root) q := by
  let m := honeycombTorusMatchingEquiv n a b hn M
  let l := Classical.choose x.property
  let v := interfaceAnchoredPeriodTranslation m root.val.1 height l
  obtain ⟨r, hr, rfl⟩ := hq
  intro z hz
  change z ∈ (projectedPlaquetteTriangles (interfaceTranslateBond v r) : Set HexVertex) at hz
  rw [projectedPlaquetteTriangles_translateBond, diagProj_anchoredPeriodTranslation] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact Classical.choose_spec x.property ⟨w, ⟨r, hr, hw⟩, rfl⟩

private theorem mobiusCoefficient_map {A B : Type*} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (J : Finset A)
    (f : Finset B → ℤ) :
    interfacePerturbedMobiusCoefficient f (J.map e) =
      interfacePerturbedMobiusCoefficient (fun K => f (K.map e)) J := by
  have hp : (J.map e).powerset = J.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    rw [Finset.map_eq_image e, Finset.powerset_image, Finset.map_eq_image]
    congr 1
    funext K
    exact (Finset.map_eq_image e K).symm
  unfold interfacePerturbedMobiusCoefficient
  rw [hp, Finset.sum_map, Finset.card_map]
  apply Finset.sum_congr rfl
  intro K _
  change (-1 : ℤ) ^ (J.card - (K.map e).card) * f (K.map e) = _
  rw [Finset.card_map]

/-- The same actual block embedding preserves anchored contact bits for every
subset and the resulting signed Möbius interaction weights, under arbitrary
period maps (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirstGas_historyBlocks_normalizedContact {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let e : AuxiliaryLiftFirstNormalizedBlock N₀ ≃ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        let Blocks := {B : AuxiliaryLiftFirstNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let Labels (Q : InterfaceMatchingSector) :=
          InterfaceLabelsOverPattern U.family (U.sectorEquiv.symm Q)
            (U.projectedCarrier (some (U.sectorEquiv.symm Q))) P root
        ∃ copy : Blocks ↪ AuxiliaryLiftFirstNormalizedBlock N₀,
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            AuxiliaryLiftFirstRootedFaceCopy (auxiliaryPeriodMap M₀) (auxiliaryPeriodMap N₀)
              (P.liftComponent root) ((a, a, a) - (b, b, b))
              {f | f ∈ auxiliaryLiftFirstExpandedFaces B.val.val}
              {f | f ∈ auxiliaryLiftFirstExpandedFaces (copy B).val} ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ (x : Labels M₀),
            let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x
            let source := U.sectorEquiv.symm M₀
            let e₀ : AuxiliaryLiftFirstNormalizedBlock M₀ ≃ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv source) :=
              Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply M₀).symm)
            let dstBlock := copy.trans e.toEmbedding
            let srcBlock := (Function.Embedding.subtype _).trans e₀.toEmbedding
            (∀ J : Finset Blocks, auxiliaryLiftFirstNormalizedContact U s' y.val (J.map dstBlock) =
              auxiliaryLiftFirstNormalizedContact U source x.val (J.map srcBlock)) ∧
            ∀ J : Finset Blocks,
              auxiliaryLiftFirstNormalizedInteractionWeight U s' t (J.map dstBlock) y.val =
                auxiliaryLiftFirstNormalizedInteractionWeight U source t (J.map srcBlock) x.val := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b e Blocks Labels
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  have copied (B : Blocks) := auxiliaryLiftFirstGas_normalizedBlock_copy U s h₃M t g
    B.val B.property P hP root hM hWin N hN hTiles height
  let block (B : Blocks) : AuxiliaryLiftFirstNormalizedBlock N₀ := (copied B).choose
  have hcopy (B : Blocks) (c : Cube) (hc : MeetsW (P.liftComponent root) c) :
      (block B).val.history.interface (c - D) = B.val.val.history.interface (c - A) := by
    have hI := (copied B).choose_spec.2.2.1
    obtain ⟨Z, hZ, _, _, hIZ, _, _, _, _⟩ :=
      auxiliaryLiftFirstGas_historyBlock_copy U s h₃M t g B.val B.property
        P hP root hM hWin N hN hTiles height
    have hYZ : (block B).val = Z := auxiliaryHistory_interface_injective N₀
      (auxiliaryStageCopy_eq_of_support N₀.planeMatching (P.liftComponent root) A D
        (auxiliaryReference M₀) B.val.val.history.interface (block B).val.history.interface
        Z.history.interface hI hIZ)
    exact (congrArg (fun H : AuxiliaryInterfaceHistory N₀ => H.history.interface (c - D)) hYZ).trans (hZ c hc).2.2
  have hinj : Function.Injective block := by
    intro B C h
    let B' : AuxiliaryLiftFirstBlockAt M₀ P :=
      ⟨B.val, auxiliaryLiftFirstGas_historyBlock_window_subset U s t g B.val B.property P hWin⟩
    let C' : AuxiliaryLiftFirstBlockAt M₀ P :=
      ⟨C.val, auxiliaryLiftFirstGas_historyBlock_window_subset U s t g C.val C.property P hWin⟩
    have he : B' = C' := auxiliaryLiftFirst_supportedBlock_eq_of_trace P hP root B' C' a (by
      intro c hc
      exact (hcopy B c ⟨0, hc 0⟩).symm.trans
        ((congrArg (fun D' : AuxiliaryLiftFirstNormalizedBlock N₀ => D'.val.history.interface (c - D)) h).trans
          (hcopy C c ⟨0, hc 0⟩)))
    exact Subtype.ext (congrArg (fun Z : AuxiliaryLiftFirstBlockAt M₀ P => Z.val) he)
  let copy : Blocks ↪ AuxiliaryLiftFirstNormalizedBlock N₀ := ⟨block, hinj⟩
  refine ⟨copy, fun B => ?_, ?_⟩
  · have h := (copied B).choose_spec
    exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩
  intro x y src e₀ dstBlock srcBlock
  suffices hcontact : ∀ J : Finset Blocks,
      auxiliaryLiftFirstNormalizedContact U s' y.val (J.map dstBlock) =
        auxiliaryLiftFirstNormalizedContact U src x.val (J.map srcBlock) by
    refine ⟨hcontact, fun J => ?_⟩
    unfold auxiliaryLiftFirstNormalizedInteractionWeight
    erw [mobiusCoefficient_map dstBlock J (auxiliaryLiftFirstNormalizedContact U s' y.val),
      mobiusCoefficient_map srcBlock J (auxiliaryLiftFirstNormalizedContact U src x.val)]
    rw [funext hcontact]
    unfold contactActivity
    rw [← U.labelLift_mass M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x,
      ← U.labelLift_coefficient M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x]
    rfl
  intro J
  let carrier := interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv
    U.auxiliaryPlaquetteEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
  let source := carrier M₀.matching P root height x
  let target := carrier N P root height y
  obtain ⟨l, hl, hperiod⟩ := U.labelLift_carrier M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
    M₀.matching N P hP hM hN root height x
  let period := matchingPeriodHom N₀.planeMatching l.val
  change target = interfaceTranslateBondSet (matchingPeriodHom M₀.planeMatching l.val) source at hl
  change matchingPeriodHom M₀.planeMatching l.val = period at hperiod
  rw [hperiod] at hl
  have href := auxiliaryRootedReference_spin_eq_of_meets M₀.planeMatching N₀.planeMatching
    P hM hN root height
  have translate_plaquette {σ τ : Cube → Bool}
      (hp : CylPeriodic (matchingPeriodHom N₀.planeMatching) τ)
      (hc : ∀ c, MeetsW (P.liftComponent root) c → τ (c - D) = σ (c - A))
      (q : Bond) (hq : IsWBond (P.liftComponent root) q) :
      IsReferencePlaquette τ (interfaceTranslateBond (-D) (interfaceTranslateBond period q)) ↔
        IsReferencePlaquette σ (interfaceTranslateBond (-A) q) := by
    obtain ⟨hz, hw⟩ := meetsW_of_face hq
    change τ (q.1 + period + -D) ≠ τ (q.1 + period + -D + TiltedIsing.unitVec q.2) ↔
      σ (q.1 + -A) ≠ σ (q.1 + -A + TiltedIsing.unitVec q.2)
    rw [show q.1 + period + -D = q.1 - D + period by abel,
      show q.1 - D + period + TiltedIsing.unitVec q.2 =
        (q.1 + TiltedIsing.unitVec q.2 - D) + period by abel,
      hp l.val (q.1 - D), hp l.val (q.1 + TiltedIsing.unitVec q.2 - D),
      hc q.1 hz, hc _ hw]
    simp only [sub_eq_add_neg, add_right_comm q.1]
  have test (q : Bond) (hq : q ∈ source) :
      Xor (IsReferencePlaquette (auxiliaryReference N₀)
          (interfaceTranslateBond (-D) (interfaceTranslateBond period q)))
        (∃ B ∈ J, Xor
          (IsReferencePlaquette (copy B).val.history.interface
            (interfaceTranslateBond (-D) (interfaceTranslateBond period q)))
          (IsReferencePlaquette (auxiliaryReference N₀)
            (interfaceTranslateBond (-D) (interfaceTranslateBond period q)))) ↔
      Xor (IsReferencePlaquette (auxiliaryReference M₀) (interfaceTranslateBond (-A) q))
        (∃ B ∈ J, Xor
          (IsReferencePlaquette B.val.val.history.interface (interfaceTranslateBond (-A) q))
          (IsReferencePlaquette (auxiliaryReference M₀) (interfaceTranslateBond (-A) q))) := by
    have hW := anchoredCarrier_in_lift U M₀.localEmbedding M₀.matching P root height x q hq
    have hRef := translate_plaquette (auxiliaryReference_periodic N₀)
      (fun c hc => (href c hc).symm) q hW
    simp only [hRef]
    have hJ (B : Blocks) := translate_plaquette (copy B).val.history.interfaceAdmissible.1
      (hcopy B) q hW
    simp only [hJ]
  have hTest : auxiliaryAnchoredContactTest target D (auxiliaryReference N₀)
    (fun B => (copy B).val.history.interface) J ↔
    auxiliaryAnchoredContactTest source A (auxiliaryReference M₀)
      (fun B => B.val.val.history.interface) J := by
    rw [hl]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, ht⟩
      exact ⟨q, hq, (test q hq).mp ht⟩
    · rintro ⟨q, hq, ht⟩
      exact ⟨_, ⟨q, hq, rfl⟩, (test q hq).mpr ht⟩
  have dstActive (B : Blocks) : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryLiftFirstGasPattern_verticalActive_of_block U s t h₃M g B.val B.property N hTiles
  have hs : U.sectorEquiv src = M₀ := U.sectorEquiv.apply_symm_apply M₀
  have ht : U.sectorEquiv s' = N₀ := U.sectorEquiv.apply_symm_apply N₀
  have hsFin (B : Blocks) :=
    auxiliaryHistory_plaquettes_finite U src (srcBlock B).val (hs.symm ▸ h₃M)
  have htFin (B : Blocks) :=
    auxiliaryHistory_plaquettes_finite U s' (dstBlock B).val (ht.symm ▸ dstActive B)
  change auxiliaryLiftFirstNormalizedContact U s' y.val (J.map dstBlock) =
    auxiliaryLiftFirstNormalizedContact U src x.val (J.map srcBlock)
  rw [normalizedContact_eq_anchored U s' y.val dstBlock J target D htFin
    (anchoredCarrier_plaquette_iff U M₀.localEmbedding N P root height y),
    normalizedContact_eq_anchored U src x.val srcBlock J source A hsFin
      (anchoredCarrier_plaquette_iff U M₀.localEmbedding M₀.matching P root height x)]
  have cast_interface (Q Q' : InterfaceMatchingSector) (h : Q = Q') (Z : AuxiliaryLiftFirstNormalizedBlock Q) :
      (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) Z).val.history.interface =
        Z.val.history.interface := by
    subst Q'
    rfl
  have hsCfg : (fun B : Blocks => (srcBlock B).val.history.interface) =
      fun B => B.val.val.history.interface :=
    funext fun B => cast_interface _ _ hs.symm B.val
  have htCfg : (fun B : Blocks => (dstBlock B).val.history.interface) =
      fun B => (copy B).val.history.interface :=
    funext fun B => cast_interface _ _ ht.symm (copy B)
  apply if_congr ?_ rfl rfl
  rw [hsCfg, htCfg, congrArg auxiliaryReference ht, congrArg auxiliaryReference hs]
  exact hTest

/-- At the canonical reference height, the planar image of an eligible
label projects to exactly its cylinder plaquette carrier. -/
theorem auxiliaryLiftFirst_planarLabel_plaquette_iff {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)))) P root) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let height := matchingHeight S.planeMatching root.val.1
    let y := U.planarLabelLift n a b hn M P hP hM root height ht x
    ∀ p : U.family.Plaquette (some s), p ∈ U.family.carrier (some s) x.val ↔
      ∃ q ∈ U.liftedCarrier none y.val,
        interfaceCylinderPlaquetteProjection (U.sectorEquiv s) q = U.auxiliaryPlaquetteEquiv s p := by
  intro S s height y p
  have hc := anchoredCarrier_plaquette_iff U hn M P root height x p
  have hk : height - matchingHeight S.planeMatching root.val.1 = 0 := sub_self _
  change p ∈ U.family.carrier (some s) x.val ↔
    ∃ q ∈ interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
      n a b hn M P root height x,
      interfaceCylinderPlaquetteProjection (U.sectorEquiv s)
        (interfaceTranslateBond (-(height - matchingHeight S.planeMatching root.val.1,
          height - matchingHeight S.planeMatching root.val.1,
          height - matchingHeight S.planeMatching root.val.1)) q) =
        U.auxiliaryPlaquetteEquiv s p at hc
  rw [hk] at hc
  have hq (q : Bond) : interfaceTranslateBond (-(0, 0, 0)) q = q := by
    change interfaceTranslateBond (-(0 : Cube)) q = q
    simp [interfaceTranslateBond]
  simp only [hq] at hc
  rw [hc, U.planarLabelLift_carrier n a b hn M P hP hM root height ht x]
  change (∃ q ∈ interfaceTranslateBondSet
      (interfaceAnchoredPeriodTranslation S.planeMatching root.val.1 height 0)
      (U.liftedCarrier none y.val), _) ↔ _
  rw [interfaceAnchoredPeriodTranslation_eq_periodHom _ _ _ rfl, map_zero]
  have hzero : interfaceTranslateBondSet 0 (U.liftedCarrier none y.val) =
      U.liftedCarrier none y.val := by
    ext q
    change (∃ b ∈ U.liftedCarrier none y.val, q = interfaceTranslateBond 0 b) ↔ _
    simp [interfaceTranslateBond]
  rw [hzero]

/-- The contact bit read from the union of the planar subset's changed
bonds and the planar reference. -/
noncomputable def auxiliaryLiftFirstPlanarNormalizedContact {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (x : U.family.Label none) {B : Type*} (φ : Cube → Bool)
    (σ : B → Cube → Bool) (J : Finset B) : ℤ :=
  if ∃ q ∈ U.liftedCarrier none x,
    Xor (IsReferencePlaquette φ q)
      (∃ B ∈ J, Xor (IsReferencePlaquette (σ B) q) (IsReferencePlaquette φ q))
  then 1 else 0

/-- On a common embedded window, contact bits of aligned histories can
be read from the planar carrier of the label for every subset. -/
theorem auxiliaryLiftFirstNormalizedContact_eq_planar_of_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)))) P root) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let height := matchingHeight S.planeMatching root.val.1
    let y := U.planarLabelLift n a b hn M P hP hM root height ht x
    ∀ {B : Type} (e : B ↪ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))
      (φ : Cube → Bool) (σ : B → Cube → Bool),
      (∀ B, (auxiliaryInterfacePlaquettes (U.sectorEquiv s) (e B).val.history.interface).Finite) →
      (∀ c, MeetsW (P.liftComponent root) c → φ c = auxiliaryReference (U.sectorEquiv s) c) →
      (∀ B c, MeetsW (P.liftComponent root) c → σ B c = (e B).val.history.interface c) →
      ∀ J : Finset B, auxiliaryLiftFirstNormalizedContact U s x.val (J.map e) =
        auxiliaryLiftFirstPlanarNormalizedContact U y.val φ σ J := by
  intro S s height y B e φ σ hfinite hφ hσ J
  have hcarrier := auxiliaryLiftFirst_planarLabel_plaquette_iff U hn M P hP hM root ht x
  have hzero (q : Bond) : interfaceTranslateBond (-(0 : Cube)) q = q := by
    simp [interfaceTranslateBond]
  have hc : ∀ p : U.family.Plaquette (some s), p ∈ U.family.carrier (some s) x.val ↔
      ∃ q ∈ U.liftedCarrier none y.val,
        interfaceCylinderPlaquetteProjection (U.sectorEquiv s)
          (interfaceTranslateBond (-(0 : Cube)) q) = U.auxiliaryPlaquetteEquiv s p := by
    simpa only [hzero] using hcarrier
  rw [normalizedContact_eq_anchored U s x.val e J (U.liftedCarrier none y.val) 0 hfinite hc]
  unfold auxiliaryLiftFirstPlanarNormalizedContact
  apply if_congr ?_ rfl rfl
  have faces (q : Bond) (hq : q ∈ U.liftedCarrier none y.val) :
      IsWBond (P.liftComponent root) q := by
    obtain ⟨p, hp, rfl⟩ := hq
    exact fun v hv => y.property ⟨p, hp, hv⟩
  have read (q : Bond) (hq : q ∈ U.liftedCarrier none y.val) :
      (IsReferencePlaquette φ q ↔ IsReferencePlaquette (auxiliaryReference (U.sectorEquiv s)) q) ∧
      ∀ B, IsReferencePlaquette (σ B) q ↔ IsReferencePlaquette (e B).val.history.interface q := by
    obtain ⟨hl, hr⟩ := meetsW_of_face (faces q hq)
    constructor
    · unfold IsReferencePlaquette
      rw [hφ _ hl, hφ _ hr]
    · intro B
      unfold IsReferencePlaquette
      rw [hσ B _ hl, hσ B _ hr]
  unfold auxiliaryAnchoredContactTest
  simp only [hzero]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    simpa only [(read q hq).1, (read q hq).2] using h
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    simpa only [← (read q hq).1, ← (read q hq).2] using h

/-- The reindexed Möbius factor and the planar label activity reproduce
the signed normalized interaction weight. -/
theorem auxiliaryLiftFirstNormalizedInteractionWeight_eq_planar_of_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (t : ℝ) (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)))) P root) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let height := matchingHeight S.planeMatching root.val.1
    let y := U.planarLabelLift n a b hn M P hP hM root height ht x
    ∀ {B : Type} [DecidableEq B] (e : B ↪ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))
      (φ : Cube → Bool) (σ : B → Cube → Bool),
      (∀ B, (auxiliaryInterfacePlaquettes (U.sectorEquiv s) (e B).val.history.interface).Finite) →
      (∀ c, MeetsW (P.liftComponent root) c → φ c = auxiliaryReference (U.sectorEquiv s) c) →
      (∀ B c, MeetsW (P.liftComponent root) c → σ B c = (e B).val.history.interface c) →
      ∀ J : Finset B, auxiliaryLiftFirstNormalizedInteractionWeight U s t (J.map e) x.val =
        contactActivity U.family t none y.val *
          (interfacePerturbedMobiusCoefficient
            (auxiliaryLiftFirstPlanarNormalizedContact U y.val φ σ) J : ℝ) := by
  intro S s height y B _ e φ σ hfinite hφ hσ J
  have h := auxiliaryLiftFirstNormalizedContact_eq_planar_of_agreement U hn M P hP hM root ht x
    e φ σ hfinite hφ hσ
  unfold auxiliaryLiftFirstNormalizedInteractionWeight
  rw [mobiusCoefficient_map e J, funext h]
  unfold contactActivity
  rw [U.planarLabelLift_mass n a b hn M P hP hM root height ht x,
    U.planarLabelLift_coefficient n a b hn M P hP hM root height ht x]

end TiltedIsing.Impl.RG
