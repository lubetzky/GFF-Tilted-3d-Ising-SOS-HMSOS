-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerTiles
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockCopyInjective
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCommonWindow
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelIncidence
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Interface.InterfaceCarrierFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport

/-! # Contact tests on the copied normalized blocks -/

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
    (e : B ↪ AuxiliaryNormalizedBlock (U.sectorEquiv s)) (J : Finset B)
    (carrier : Set Bond) (offset : Cube)
    (hfinite : ∀ B, (auxiliaryInterfacePlaquettes (U.sectorEquiv s) (e B).val.history.interface).Finite)
    (hc : ∀ p : U.family.Plaquette (some s), p ∈ U.family.carrier (some s) x ↔
      ∃ q ∈ carrier, interfaceCylinderPlaquetteProjection (U.sectorEquiv s)
          (interfaceTranslateBond (-offset) q) = U.auxiliaryPlaquetteEquiv s p) :
    auxiliaryNormalizedContact U s x (J.map e) =
      if auxiliaryAnchoredContactTest carrier offset (auxiliaryReference (U.sectorEquiv s))
        (fun B => (e B).val.history.interface) J then 1 else 0 := by
  let S := U.sectorEquiv s
  let φ := auxiliaryReference S
  let ref := interfacePerturbedContactFaces U s φ
  have read (p : U.family.Plaquette (some s)) (q : Bond)
      (hp : interfaceCylinderPlaquetteProjection S q = U.auxiliaryPlaquetteEquiv s p) :
      p ∈ (ref ∆ (J.map e).biUnion (auxiliaryNormalizedBlockChange U s)) ↔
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
        p ∈ auxiliaryNormalizedBlockChange U s (e B) ↔
          Xor (IsReferencePlaquette (e B).val.history.interface q) (IsReferencePlaquette φ q) := by
      change p ∈ (interfacePerturbedContactFaces U s (e B).val.history.interface ∆ ref) ↔ _
      rw [Finset.mem_symmDiff, hblock B, href']
      rfl
    have hchange : (p ∈ (J.map e).biUnion (auxiliaryNormalizedBlockChange U s)) ↔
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
  unfold auxiliaryNormalizedContact
  apply if_congr ?_ rfl rfl
  change (∃ p ∈ (ref ∆ (J.map e).biUnion (auxiliaryNormalizedBlockChange U s)),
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

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
The actual normalized block embedding preserves the contact bit on the
anchored carrier of every retained label, for every subset of the blocks.
The stabilizer period in the label lift disappears from the destination
test by periodicity. This verifies the carrier and subset-history contact
tests. Reindexing the powerset preserves the Möbius coefficient, hence the
signed normalized interaction weight. The same embedding preserves the
changed-triangle set and uses the exact copied owner tiles. When the
period maps agree it retains the complete expanded footprint in torus
tile coordinates (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlocks_normalizedContact {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let e : AuxiliaryNormalizedBlock N₀ ≃ AuxiliaryNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        let Blocks := {B : AuxiliaryNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let Labels (Q : InterfaceMatchingSector) :=
          InterfaceLabelsOverPattern U.family (U.sectorEquiv.symm Q)
            (U.projectedCarrier (some (U.sectorEquiv.symm Q))) P root
        ∃ copy : Blocks ↪ AuxiliaryNormalizedBlock N₀,
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            AuxiliaryOldOwnerDirectionTilesAgree N B.val.val (copy B).val ∧
            @auxiliaryBlockChangedTriangles M₀ B.val.val =
              @auxiliaryBlockChangedTriangles N₀ (copy B).val ∧
            @auxiliaryBlockExpandedTiles M₀ B.val.val ⊆
              @auxiliaryBlockExpandedTiles N₀ (copy B).val ∧
            (auxiliaryPeriodMap M₀ = auxiliaryPeriodMap N₀ →
              @auxiliaryBlockExpandedTiles M₀ B.val.val =
                @auxiliaryBlockExpandedTiles N₀ (copy B).val) ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ (x : Labels M₀),
            let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x
            let source := U.sectorEquiv.symm M₀
            let e₀ : AuxiliaryNormalizedBlock M₀ ≃ AuxiliaryNormalizedBlock (U.sectorEquiv source) :=
              Equiv.cast (congrArg AuxiliaryNormalizedBlock (U.sectorEquiv.apply_symm_apply M₀).symm)
            let dstBlock := copy.trans e.toEmbedding
            let srcBlock := (Function.Embedding.subtype _).trans e₀.toEmbedding
            (∀ J : Finset Blocks, auxiliaryNormalizedContact U s' y.val (J.map dstBlock) =
              auxiliaryNormalizedContact U source x.val (J.map srcBlock)) ∧
            ∀ J : Finset Blocks,
              auxiliaryNormalizedInteractionWeight U s' t (J.map dstBlock) y.val =
                auxiliaryNormalizedInteractionWeight U source t (J.map srcBlock) x.val := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b e Blocks Labels
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  have copied (B : Blocks) := auxiliaryGas_historyBlock_copy_oldOwnerDirectionTiles U s h₃M t g
    B.val B.property P hP root hM hWin N hTiles hN height
  let block (B : Blocks) : AuxiliaryNormalizedBlock N₀ := (copied B).choose
  have hcopy (B : Blocks) (c : Cube) (hc : MeetsW (P.liftComponent root) c) :
      (block B).val.history.interface (c - D) = B.val.val.history.interface (c - A) :=
    ((copied B).choose_spec.1 c hc).2.2
  have hinj : Function.Injective block := by
    intro B C h
    apply Subtype.ext
    apply auxiliaryNormalizedBlock_eq_of_interface_eq_on_lift U s P hP root B.val C.val
      (auxiliaryGas_historyBlock_window_subset U s t g B.val B.property P hWin)
      (auxiliaryGas_historyBlock_window_subset U s t g C.val C.property P hWin) a
    intro c hc
    have hB := hcopy B c ⟨0, hc 0⟩
    rw [h] at hB
    exact hB.symm.trans (hcopy C c ⟨0, hc 0⟩)
  let copy : Blocks ↪ AuxiliaryNormalizedBlock N₀ := ⟨block, hinj⟩
  refine ⟨copy, fun B => ?_, ?_⟩
  · have h := (copied B).choose_spec
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      auxiliaryGas_historyBlock_expandedTiles_subset_of_ownerTiles U s h₃M t g B.val B.property
        N hTiles (copy B).val h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1,
      fun hp => (h.2.2.2.2.2.2.2.2 hp).2, h.2.2.2.1⟩
  intro x y src e₀ dstBlock srcBlock
  suffices hcontact : ∀ J : Finset Blocks,
      auxiliaryNormalizedContact U s' y.val (J.map dstBlock) =
        auxiliaryNormalizedContact U src x.val (J.map srcBlock) by
    refine ⟨hcontact, fun J => ?_⟩
    unfold auxiliaryNormalizedInteractionWeight
    erw [mobiusCoefficient_map dstBlock J (auxiliaryNormalizedContact U s' y.val),
      mobiusCoefficient_map srcBlock J (auxiliaryNormalizedContact U src x.val)]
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
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B.val B.property N hTiles
  have hs : U.sectorEquiv src = M₀ := U.sectorEquiv.apply_symm_apply M₀
  have ht : U.sectorEquiv s' = N₀ := U.sectorEquiv.apply_symm_apply N₀
  have hsFin (B : Blocks) :=
    auxiliaryHistory_plaquettes_finite U src (srcBlock B).val (hs.symm ▸ h₃M)
  have htFin (B : Blocks) :=
    auxiliaryHistory_plaquettes_finite U s' (dstBlock B).val (ht.symm ▸ dstActive B)
  change auxiliaryNormalizedContact U s' y.val (J.map dstBlock) =
    auxiliaryNormalizedContact U src x.val (J.map srcBlock)
  rw [normalizedContact_eq_anchored U s' y.val dstBlock J target D htFin
    (anchoredCarrier_plaquette_iff U M₀.localEmbedding N P root height y),
    normalizedContact_eq_anchored U src x.val srcBlock J source A hsFin
      (anchoredCarrier_plaquette_iff U M₀.localEmbedding M₀.matching P root height x)]
  have cast_interface (Q Q' : InterfaceMatchingSector) (h : Q = Q') (Z : AuxiliaryNormalizedBlock Q) :
      (Equiv.cast (congrArg AuxiliaryNormalizedBlock h) Z).val.history.interface =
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

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
Each mark in an actual normalized gas term is eligible for the anchored
label lift of any connected partial matching containing the term's pattern.
The label closure is included in the footprint of the mark itself. This
works for a reference incidence and an interaction mark, with no
restriction to contractible carriers (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryGas_supportedLabelOverPattern {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (g : (auxiliaryNormalizedGasData U s t).Config)
    (m : Σ x : AuxiliaryNormalizedMarkLabel U s, AuxiliaryNormalizedMarkDecoration U s x)
    (hm : Sum.inr m ∈ g.support) :
    let S := U.sectorEquiv s
    let Λ := diagonalLattice S.n S.Θ₁ S.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (_hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport),
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      let x := m.1.elim (fun r => r.1) id
      ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some s) x) ⊆
        P.liftComponent root := by
  intro S Λ P hP root hWin x
  apply (auxiliaryLabelOverPattern_iff U s x P hP root).mpr
  let D := interfaceContactClosurePattern U (some s)
    (interfacePerturbedContactFaces U s (auxiliaryReference S)) x
  have hclosure := auxiliaryReferenceLabelClosure_covers_carrier U s x
  have hTiles : D.map (auxiliaryContactReferenceTile U s) ⊆ auxiliaryGasPatternTiles U s t g := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    apply Finset.mem_map_of_mem
    apply Finset.mem_subtype.mpr
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inr m, hm, ?_⟩
    have hp' : p.val ∈ D.image Subtype.val := Finset.mem_image_of_mem _ hp
    rcases m with ⟨r | r, decoration⟩ <;> exact hp'
  refine hclosure.trans (fun v hv => hWin ?_)
  obtain ⟨q, hq, hl⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mp hv
  exact (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨q, hTiles hq, hl⟩

/-- The actual closure of a normalized mark read in quotient tile coordinates. -/
noncomputable abbrev normalizedLabelTiles {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (x : U.family.Label (some s)) :=
  (interfaceContactClosurePattern U (some s)
    (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) x).map
    (auxiliaryContactReferenceTile U s)

private theorem blockLabel_disjoint_iff_tiles {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (B : AuxiliaryNormalizedBlock (U.sectorEquiv s))
    (x : U.family.Label (some s)) :
    Disjoint (auxiliaryNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr x)) ↔
      Disjoint (auxiliaryBlockExpandedTiles B.val)
        (normalizedLabelTiles U s x : Set _) := by
  let S := U.sectorEquiv s
  let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let A := (auxiliaryNormalizedBlockFootprint U s B).subtype (· ∈ Ref)
  let D := interfaceContactClosurePattern U (some s) Ref x
  let e := auxiliaryContactReferenceTile U s
  rw [auxiliaryNormalizedBlockFootprint_tiles U s B]
  change Disjoint _ _ ↔
    Disjoint (↑(A.map e) : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) ↑(D.map e)
  rw [Finset.disjoint_coe, Finset.disjoint_map]
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun p hB hx =>
      Finset.disjoint_left.mp h (Finset.mem_subtype.mp hB) (Finset.mem_image_of_mem _ hx)
  · intro h
    refine Finset.disjoint_left.mpr fun p hB hx => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.disjoint_left.mp h (Finset.mem_subtype.mpr hB) hq

private theorem partialMatching_commonTiles {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N)) :
    ∃ W : Finset (PeriodicTile n a b), P.support ⊆ (periodicPatternSupport n a b W : Set _) ∧
      W ⊆ canonicalMatchingTiles M ∧ W ⊆ canonicalMatchingTiles N := by
  let Λ := diagonalLattice n a b
  let _ : DecidableEq (PeriodicTile n a b) := Classical.decEq _
  let _ : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
  let W : Finset (PeriodicTile n a b) := P.labels.filter (fun p => p.1.2 = true)
  have contains (Q : HoneycombTorusMatching Λ)
      (hQ : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn Q)) : W ⊆ canonicalMatchingTiles Q := by
    intro q hq
    obtain ⟨hqP, hblack⟩ := Finset.mem_filter.mp hq
    obtain ⟨v, hv⟩ := quotientHex_surjective Λ q.1
    have hor := hQ v q.2 (hv.symm ▸ hqP)
    change Q.orientation (quotientHex Λ v) = q.2 at hor
    rw [hv] at hor
    unfold canonicalMatchingTiles
    apply Finset.mem_image.mpr
    refine ⟨q.1, ?_, Prod.ext rfl hor⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblack⟩
  refine ⟨W, ?_, contains M hM, contains N hN⟩
  rintro v ⟨i, hv⟩
  apply (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr
  by_cases hb : v.2 = true
  · exact ⟨(v, i), Finset.mem_filter.mpr ⟨hv, hb⟩, Or.inl rfl⟩
  · let q : PeriodicTile n a b := (quotientNeighbor Λ v i, i)
    have hq : q.1.2 = true := by
      rcases v with ⟨z, c⟩
      cases c <;> simp_all [q, quotientNeighbor]
    exact ⟨q, Finset.mem_filter.mpr ⟨P.paired v i hv, hq⟩,
      Or.inr (quotientNeighbor_involutive Λ i v).symm⟩

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
Every supported interaction mark of a valid normalized gas term has an
anchored label in the other matching with the same projected triangle
carrier and the same interaction activity on the copied required blocks.
The equality includes the power and factorial for every multiplicity. The destination decoration is
valid on the copied required blocks and gives the same actual gas object
weight, even when period maps differ away from the stabilizer. -/
theorem auxiliaryGas_supportedInteractionWeight_copy {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (hg : (auxiliaryNormalizedGasData U s t).Valid g) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let Blocks := {B : AuxiliaryNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let e : AuxiliaryNormalizedBlock N₀ ≃ AuxiliaryNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        ∃ copy : Blocks ↪ AuxiliaryNormalizedBlock N₀,
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            @auxiliaryBlockExpandedTiles M₀ B.val.val ⊆ @auxiliaryBlockExpandedTiles N₀ (copy B).val ∧
            (auxiliaryPeriodMap M₀ = auxiliaryPeriodMap N₀ →
              @auxiliaryBlockExpandedTiles M₀ B.val.val = @auxiliaryBlockExpandedTiles N₀ (copy B).val) ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ (x : U.family.Label (some s)) (J : AuxiliaryNormalizedMarkDecoration U s (.inr x)),
            Sum.inr ⟨Sum.inr x, J⟩ ∈ g.support →
            let J' := (J.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding)
            let src := U.sectorEquiv.symm M₀
            let he : s = src := (U.sectorEquiv.symm_apply_apply s).symm
            ∃ x₀ : InterfaceLabelsOverPattern U.family src (U.projectedCarrier (some src)) P root,
              x₀.val = cast (congrArg (fun w => U.family.Label (some w)) he) x ∧
              let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x₀
              quotientHex Λ '' U.projectedCarrier (some s') y.val =
                quotientHex Λ '' U.projectedCarrier (some s) x ∧
              auxiliaryNormalizedInteractionWeight U s' t J' y.val =
                auxiliaryNormalizedInteractionWeight U s t J.val x ∧
              ∃ K : AuxiliaryNormalizedMarkDecoration U s' (.inr y.val),
                K.val = J' ∧ ∀ l,
                  (auxiliaryNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inr y.val, K⟩) l =
                  (auxiliaryNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr x, J⟩) l := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b Blocks e
  obtain ⟨copy, hcopy, hcontact⟩ := auxiliaryGas_historyBlocks_normalizedContact U s h₃M t g
    P hP root hM hWin N hTiles hN height
  let copy' := copy.trans e.toEmbedding
  refine ⟨copy, fun B => ⟨(hcopy B).1, (hcopy B).2.2.2⟩, ?_⟩
  intro x J hx J' src he
  have hsub : ∀ B ∈ J.val, Sum.inl B ∈ g.support := fun B hB =>
    Finsupp.mem_support_iff.mpr (hg.2.2 ⟨Sum.inr x, J⟩ (Finsupp.mem_support_iff.mp hx) B hB)
  have hxP := auxiliaryGas_supportedLabelOverPattern U s t g ⟨Sum.inr x, J⟩ hx P hP root hWin
  let F (w : U.family.Sector) := U.family.Label (some w)
  let x' : F src := cast (congrArg F he) x
  have cast_projection (w : U.family.Sector) (h : s = w) :
      U.projectedCarrier (some w) (cast (congrArg F h) x) =
        U.projectedCarrier (some s) x := by
    subst w
    rfl
  let x₀ : InterfaceLabelsOverPattern U.family src (U.projectedCarrier (some src)) P root :=
    ⟨x', by change ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some src) x') ⊆ _
            rw [cast_projection src he]
            exact hxP⟩
  let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height x₀
  let K := J.val.subtype (fun B => Sum.inl B ∈ g.support)
  have source_weight (w : U.family.Sector) (hw : s = w) (hS : M₀ = U.sectorEquiv w) :
      let rebased := (Function.Embedding.subtype _).trans
        (Equiv.cast (congrArg AuxiliaryNormalizedBlock hS)).toEmbedding
      auxiliaryNormalizedInteractionWeight U w t (K.map rebased) (cast (congrArg F hw) x) =
        auxiliaryNormalizedInteractionWeight U s t J.val x := by
    subst w
    dsimp only
    have he : (Equiv.cast (congrArg AuxiliaryNormalizedBlock hS)).toEmbedding =
        Function.Embedding.refl (AuxiliaryNormalizedBlock M₀) := rfl
    rw [he, Function.Embedding.trans_refl]
    rw [Finset.subtype_map_of_mem hsub]
    rfl
  have h := (hcontact x₀).2 K
  have hEq : auxiliaryNormalizedInteractionWeight U s' t J' y.val =
      auxiliaryNormalizedInteractionWeight U s t J.val x :=
    h.trans (source_weight src he (U.sectorEquiv.apply_symm_apply M₀).symm)
  have hcarrier := auxiliaryLabelLift_quotientCarrier_eq U M₀.localEmbedding
    M₀.matching N P hP hM hN root height x₀
  change quotientHex Λ '' U.projectedCarrier (some s') y.val =
    quotientHex Λ '' U.projectedCarrier (some src) x' at hcarrier
  rw [cast_projection src he] at hcarrier
  have hfactor (l : ℕ) : auxiliaryNormalizedInteractionWeight U s' t J' y.val ^ l / (l.factorial : ℝ) =
      (auxiliaryNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr x, J⟩) l := by
    rw [hEq]
    rfl
  refine ⟨x₀, rfl, hcarrier, hEq, ?_⟩
  obtain ⟨W, hW, hWM, hWN⟩ :=
    partialMatching_commonTiles M₀.localEmbedding P M₀.matching N hM hN
  have hclosure := auxiliaryLabelLift_closureTiles_eq U M₀.localEmbedding M₀.matching N
    P hP hM hN root height W hWM hWN x₀ hW
  have hsrcClosure (w : U.family.Sector) (hw : s = w) (hS : U.sectorEquiv w = M₀) :
      cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) hS)
        (normalizedLabelTiles U w (cast (congrArg F hw) x)) = normalizedLabelTiles U s x := by
    subst w
    rfl
  have hsrc : auxiliaryLabelClosureTiles U M₀.localEmbedding M₀.matching x₀.val =
      normalizedLabelTiles U s x := hsrcClosure src he (Equiv.apply_symm_apply U.sectorEquiv M₀)
  rw [hsrc] at hclosure
  have hdstDisj (Q : InterfaceMatchingSector) (hQ : N₀ = Q)
      (B : AuxiliaryNormalizedBlock N₀) (V : Finset (PeriodicTile Q.n Q.Θ₁ Q.Θ₂)) :
      Disjoint (auxiliaryBlockExpandedTiles (Equiv.cast (congrArg AuxiliaryNormalizedBlock hQ) B).val)
        (V : Set _) ↔
      Disjoint (auxiliaryBlockExpandedTiles B.val)
        ((cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
          hQ.symm) V : Finset _) : Set _) := by
    subst Q
    rfl
  have hdstClosure :
      cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
        (U.sectorEquiv.apply_symm_apply N₀)) (normalizedLabelTiles U s' y.val) =
      auxiliaryLabelClosureTiles U M₀.localEmbedding N y.val := rfl
  have hj : J'.Nonempty := by
    obtain ⟨B, hB⟩ := J.property.1
    exact ⟨copy' ⟨B, hsub B hB⟩, Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hB)⟩
  have hattach (B : AuxiliaryNormalizedBlock (U.sectorEquiv s')) (hB : B ∈ J') :
      ¬ Disjoint (auxiliaryNormalizedBlockFootprint U s' B)
        (auxiliaryNormalizedMarkFootprint U s' (.inr y.val)) := by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
    have hs := J.property.2 C.val (Finset.mem_subtype.mp hC)
    rw [blockLabel_disjoint_iff_tiles] at hs ⊢
    change ¬ Disjoint (auxiliaryBlockExpandedTiles (e (copy C)).val)
      (normalizedLabelTiles U s' y.val : Set _)
    rw [hdstDisj (U.sectorEquiv s') (U.sectorEquiv.apply_symm_apply N₀).symm (copy C)
      (normalizedLabelTiles U s' y.val)]
    rw [hdstClosure, hclosure]
    exact fun hd => hs (hd.mono_left (hcopy C).2.2.2.1)
  let K : AuxiliaryNormalizedMarkDecoration U s' (.inr y.val) := ⟨J', hj, hattach⟩
  exact ⟨K, rfl, hfactor⟩

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
The reference marks of an actual normalized gas configuration embed in
the reference marks of any matching containing its connected window.
On the same anchored lift used to copy that configuration's blocks and
interaction marks, the embedding preserves closure tiles and every
multiplicity weight, including its factorial. -/
theorem auxiliaryGas_supportedReferenceMarks_copy_with_siteTrace {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (g : (auxiliaryNormalizedGasData U s t).Config) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ)
        (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let Src := {m : AuxiliaryReferenceMark U s //
          Sum.inr ⟨Sum.inl m, PUnit.unit⟩ ∈ g.support}
        ∃ copy : Src ↪ AuxiliaryReferenceMark U s',
          ∀ m : Src,
            auxiliaryLabelClosureTiles U M₀.localEmbedding N (copy m).1 =
              normalizedLabelTiles U s m.val.1 ∧
            U.family.mass (some s') (copy m).1 = U.family.mass (some s) m.val.1 ∧
            (∀ l : ℕ,
              (auxiliaryNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inl (copy m), PUnit.unit⟩) l =
                (auxiliaryNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inl m.val, PUnit.unit⟩) l) ∧
            ∃ x : AuxiliaryWindowReferenceMark U M₀.localEmbedding M₀.matching P root,
              let src := U.sectorEquiv.symm
                (interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching)
              let original : AuxiliaryReferenceMark U src := ⟨x.1.val, x.2⟩
              let eqSector : s = src := (U.sectorEquiv.symm_apply_apply s).symm
              let y := auxiliaryWindowReferenceMarkEquiv U M₀.localEmbedding M₀.matching N
                P hP hM hN root height x
              original = Equiv.cast (congrArg (AuxiliaryReferenceMark U) eqSector) m.val ∧
                copy m = ⟨y.1.val, y.2⟩ := by
  intro M₀ Λ P hP root hM hWin N hN height N₀ s' Src
  let src := U.sectorEquiv.symm M₀
  have he : s = src := (U.sectorEquiv.symm_apply_apply s).symm
  let rebase : AuxiliaryReferenceMark U s ≃ AuxiliaryReferenceMark U src :=
    Equiv.cast (congrArg (AuxiliaryReferenceMark U) he)
  have rebase_spec (w : U.family.Sector) (hw : s = w) (m : AuxiliaryReferenceMark U s) :
      let m' := Equiv.cast (congrArg (AuxiliaryReferenceMark U) hw) m
      U.projectedCarrier (some w) m'.1 = U.projectedCarrier (some s) m.1 ∧
        U.family.mass (some w) m'.1 = U.family.mass (some s) m.1 ∧
        auxiliaryReferenceMarkWeight U w t m' = auxiliaryReferenceMarkWeight U s t m := by
    subst w
    exact ⟨rfl, rfl, rfl⟩
  let Source := InterfaceLabelsOverPattern U.family src (U.projectedCarrier (some src)) P root
  let Target := InterfaceLabelsOverPattern U.family s' (U.projectedCarrier (some s')) P root
  let labels : Source ≃ Target := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
    M₀.matching N P hP hM hN root height
  let markLift (m : Src) : Source := ⟨(rebase m.val).1, by
    change ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some src) (rebase m.val).1) ⊆ _
    rw [(rebase_spec src he m.val).1]
    exact auxiliaryGas_supportedLabelOverPattern U s t g _ m.property P hP root hWin⟩
  let sourceMark (m : Src) : Σ x : Source, ↥(auxiliaryReferenceMarkSites U src x.val) :=
    ⟨markLift m, (rebase m.val).2⟩
  have hSource : Function.Injective sourceMark := by
    intro m₁ m₂ h
    apply Subtype.ext
    apply rebase.injective
    exact congrArg (fun q : Σ x : Source, ↥(auxiliaryReferenceMarkSites U src x.val) =>
      (⟨q.1.val, q.2⟩ : AuxiliaryReferenceMark U src)) h
  have hc (x : Source) :
      (auxiliaryReferenceMarkSites U src x.val).card =
        (auxiliaryReferenceMarkSites U s' (labels x).val).card :=
    (auxiliaryLabelLift_referenceSites_card_eq U M₀.localEmbedding M₀.matching N P hP hM hN root
      height x).symm
  let reindex := auxiliaryWindowReferenceMarkEquiv U M₀.localEmbedding M₀.matching N
    P hP hM hN root height
  let forget (q : Σ y : Target, ↥(auxiliaryReferenceMarkSites U s' y.val)) :
      AuxiliaryReferenceMark U s' := ⟨q.1.val, q.2⟩
  have hForget : Function.Injective forget := by
    intro q r h
    have he₁ : q.1 = r.1 := Subtype.ext (congrArg Sigma.fst h)
    refine Sigma.ext he₁ ?_
    cases q with
    | mk x p =>
      cases r with
      | mk y q =>
        cases he₁
        exact (Sigma.mk.inj h).2
  let copy : Src ↪ AuxiliaryReferenceMark U s' :=
    ⟨forget ∘ reindex ∘ sourceMark, hForget.comp (reindex.injective.comp hSource)⟩
  obtain ⟨W, hW, hWM, hWN⟩ :=
    partialMatching_commonTiles M₀.localEmbedding P M₀.matching N hM hN
  have hmass (m : Src) : U.family.mass (some src) (rebase m.val).1 =
      U.family.mass (some s') (labels (markLift m)).val :=
    U.labelLift_mass M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height
      (markLift m)
  refine ⟨copy, fun m => ⟨?_, (hmass m).symm.trans (rebase_spec src he m.val).2.1, ?_, ?_⟩⟩
  · change auxiliaryLabelClosureTiles U M₀.localEmbedding N (labels (markLift m)).val =
      normalizedLabelTiles U s m.val.1
    have ht := auxiliaryLabelLift_closureTiles_eq U M₀.localEmbedding M₀.matching N
      P hP hM hN root height W hWM hWN (markLift m) hW
    refine ht.trans ?_
    have hr (w : U.family.Sector) (hw : s = w) (hS : U.sectorEquiv w = M₀) :
        cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) hS)
          (normalizedLabelTiles U w (Equiv.cast (congrArg (AuxiliaryReferenceMark U) hw) m.val).1) =
          normalizedLabelTiles U s m.val.1 := by
      subst w
      rfl
    exact hr src he (U.sectorEquiv.apply_symm_apply M₀)
  · intro l
    have hweight : auxiliaryReferenceMarkWeight U s' t (copy m) =
        auxiliaryReferenceMarkWeight U src t (rebase m.val) := by
      unfold auxiliaryReferenceMarkWeight contactActivity
      change U.family.coefficient (some s') (labels (markLift m)).val *
          Real.exp (-t * (U.family.mass (some s') (labels (markLift m)).val : ℝ)) /
            (auxiliaryReferenceMarkSites U s' (labels (markLift m)).val).card = _
      rw [← hc (markLift m)]
      have hw := U.labelLift_coefficient M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N
        P hP hM hN root height (markLift m)
      change U.family.coefficient (some src) (rebase m.val).1 =
        U.family.coefficient (some s') (labels (markLift m)).val at hw
      rw [← hmass m, ← hw]
    change auxiliaryReferenceMarkWeight U s' t (copy m) ^ l / (l.factorial : ℝ) =
      auxiliaryReferenceMarkWeight U s t m.val ^ l / (l.factorial : ℝ)
    rw [hweight, (rebase_spec src he m.val).2.2]

  · exact ⟨sourceMark m, rfl, rfl⟩

/-- Reference marks on a supported configuration embed with their closure,
mass and factorial weights. -/
theorem auxiliaryGas_supportedReferenceMarks_copy {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (g : (auxiliaryNormalizedGasData U s t).Config) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ)
        (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let Src := {m : AuxiliaryReferenceMark U s //
          Sum.inr ⟨Sum.inl m, PUnit.unit⟩ ∈ g.support}
        ∃ copy : Src ↪ AuxiliaryReferenceMark U s',
          ∀ m : Src,
            auxiliaryLabelClosureTiles U M₀.localEmbedding N (copy m).1 =
              normalizedLabelTiles U s m.val.1 ∧
            U.family.mass (some s') (copy m).1 = U.family.mass (some s) m.val.1 ∧
            ∀ l : ℕ,
              (auxiliaryNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inl (copy m), PUnit.unit⟩) l =
                (auxiliaryNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inl m.val, PUnit.unit⟩) l := by
  intro M₀ Λ P hP root hM hWin N hN height N₀ s' Src
  obtain ⟨copy, hcopy⟩ := auxiliaryGas_supportedReferenceMarks_copy_with_siteTrace U s t g
    P hP root hM hWin N hN height
  exact ⟨copy, fun m => ⟨(hcopy m).1, (hcopy m).2.1, (hcopy m).2.2.1⟩⟩

/-- The interaction objects of a valid normalized term embed injectively
on the same copied blocks. Their exact required sets, quotient footprints
and factorial-weighted activities are preserved (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryGas_supportedInteractionMarks_copy_with_labelTrace {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (hg : (auxiliaryNormalizedGasData U s t).Valid g) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let e : AuxiliaryNormalizedBlock N₀ ≃ AuxiliaryNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        let Blocks := {B : AuxiliaryNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let Marks (w : U.family.Sector) :=
          Σ x : U.family.Label (some w), AuxiliaryNormalizedMarkDecoration U w (.inr x)
        let Src := {m : Marks s // Sum.inr ⟨Sum.inr m.1, m.2⟩ ∈ g.support}
        ∃ (copy : Blocks ↪ AuxiliaryNormalizedBlock N₀) (marks : Src ↪ Marks s'),
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            @auxiliaryBlockExpandedTiles M₀ B.val.val ⊆ @auxiliaryBlockExpandedTiles N₀ (copy B).val ∧
            (auxiliaryPeriodMap M₀ = auxiliaryPeriodMap N₀ →
              @auxiliaryBlockExpandedTiles M₀ B.val.val = @auxiliaryBlockExpandedTiles N₀ (copy B).val) ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ m,
            (marks m).2.val =
              (m.val.2.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding) ∧
            auxiliaryLabelClosureTiles U M₀.localEmbedding N (marks m).1 =
              normalizedLabelTiles U s m.val.1 ∧
            U.family.mass (some s') (marks m).1 = U.family.mass (some s) m.val.1 ∧
            (∀ l : ℕ,
              (auxiliaryNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inr (marks m).1, (marks m).2⟩) l =
                (auxiliaryNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr m.val.1, m.val.2⟩) l) ∧
            ∃ x : InterfaceLabelsOverPattern U.family (U.sectorEquiv.symm M₀)
                (U.projectedCarrier (some (U.sectorEquiv.symm M₀))) P root,
              x.val = cast (congrArg (fun w => U.family.Label (some w))
                (U.sectorEquiv.symm_apply_apply s).symm) m.val.1 ∧
              (marks m).1 = (U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
                M₀.matching N P hP hM hN root height x).val := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b e Blocks Marks Src
  obtain ⟨copy, hcopy, hmarks⟩ := auxiliaryGas_supportedInteractionWeight_copy U s h₃M t g hg
    P hP root hM hWin N hTiles hN height
  let src := U.sectorEquiv.symm M₀
  let he : s = src := (U.sectorEquiv.symm_apply_apply s).symm
  let L (w : U.family.Sector) := U.family.Label (some w)
  let lift := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root height
  let x (m : Src) := (hmarks m.val.1 m.val.2 m.property).choose
  have hx (m : Src) : (x m).val = cast (congrArg L he) m.val.1 :=
    (hmarks m.val.1 m.val.2 m.property).choose_spec.1
  let decoration (m : Src) := (hmarks m.val.1 m.val.2 m.property).choose_spec.2.2.2.choose
  have hd (m : Src) : (decoration m).val =
      (m.val.2.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding) :=
    (hmarks m.val.1 m.val.2 m.property).choose_spec.2.2.2.choose_spec.1
  let f (m : Src) : Marks s' := ⟨(lift (x m)).val, decoration m⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hlabel : a.val.1 = b.val.1 := by
      have h : lift (x a) = lift (x b) := Subtype.ext (congrArg Sigma.fst hab)
      have hxEq := congrArg Subtype.val (lift.injective h)
      change (x a).val = (x b).val at hxEq
      rw [hx a, hx b] at hxEq
      exact (Equiv.cast (congrArg L he)).injective hxEq
    have hdec : a.val.2.val = b.val.2.val := by
      have hdEq := congrArg (fun m : Marks s' => m.2.val) hab
      change (decoration a).val = (decoration b).val at hdEq
      rw [hd a, hd b] at hdEq
      have hJ := congrArg (Finset.map (Function.Embedding.subtype _))
        (Finset.map_injective _ hdEq)
      have hs (m : Src) : ∀ B ∈ m.val.2.val, Sum.inl B ∈ g.support := fun B hB =>
        Finsupp.mem_support_iff.mpr (hg.2.2 ⟨Sum.inr m.val.1, m.val.2⟩
          (Finsupp.mem_support_iff.mp m.property) B hB)
      rwa [Finset.subtype_map_of_mem (hs a), Finset.subtype_map_of_mem (hs b)] at hJ
    have sameMark (m m' : Marks s) (h₁ : m.1 = m'.1) (h₂ : m.2.val = m'.2.val) : m = m' := by
      rcases m with ⟨u, j⟩
      rcases m' with ⟨v, k⟩
      change u = v at h₁
      subst v
      exact congrArg (Sigma.mk u) (Subtype.ext h₂)
    exact Subtype.ext (sameMark a.val b.val hlabel hdec)
  refine ⟨copy, ⟨f, hinj⟩, hcopy, fun m => ⟨hd m, ?_, ?_, ?_, ⟨x m, hx m, rfl⟩⟩⟩
  · obtain ⟨W, hW, hWM, hWN⟩ :=
      partialMatching_commonTiles M₀.localEmbedding P M₀.matching N hM hN
    have ht := auxiliaryLabelLift_closureTiles_eq U M₀.localEmbedding M₀.matching N
      P hP hM hN root height W hWM hWN (x m) hW
    refine ht.trans ?_
    have hr (w : U.family.Sector) (hw : s = w) (hS : U.sectorEquiv w = M₀) :
        cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) hS)
          (normalizedLabelTiles U w (cast (congrArg L hw) m.val.1)) =
          normalizedLabelTiles U s m.val.1 := by
      subst w
      rfl
    change cast (congrArg (fun S : InterfaceMatchingSector => Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
      (U.sectorEquiv.apply_symm_apply M₀)) (normalizedLabelTiles U src (x m).val) = _
    rw [hx m]
    exact hr src he (U.sectorEquiv.apply_symm_apply M₀)
  · have h := U.labelLift_mass M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding M₀.matching N P hP hM hN root
      height (x m)
    change U.family.mass (some s') (lift (x m)).val = U.family.mass (some s) m.val.1
    have hrebase (w : U.family.Sector) (hw : s = w) :
        U.family.mass (some w) (cast (congrArg L hw) m.val.1) = U.family.mass (some s) m.val.1 := by
      subst w
      rfl
    exact h.symm.trans ((congrArg (U.family.mass (some src)) (hx m)).trans (hrebase src he))
  · exact (hmarks m.val.1 m.val.2 m.property).choose_spec.2.2.2.choose_spec.2

/-- Interaction mark objects transport their exact required blocks and
preserve closure, mass and factorial weights. -/
theorem auxiliaryGas_supportedInteractionMarks_copy {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (h₃M : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (hg : (auxiliaryNormalizedGasData U s t).Valid g) :
    let M₀ := U.sectorEquiv s
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let e : AuxiliaryNormalizedBlock N₀ ≃ AuxiliaryNormalizedBlock (U.sectorEquiv s') :=
          Equiv.cast (congrArg AuxiliaryNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
        let Blocks := {B : AuxiliaryNormalizedBlock M₀ // Sum.inl B ∈ g.support}
        let Marks (w : U.family.Sector) :=
          Σ x : U.family.Label (some w), AuxiliaryNormalizedMarkDecoration U w (.inr x)
        let Src := {m : Marks s // Sum.inr ⟨Sum.inr m.1, m.2⟩ ∈ g.support}
        ∃ (copy : Blocks ↪ AuxiliaryNormalizedBlock N₀) (marks : Src ↪ Marks s'),
          (∀ B, (copy B).val.history.excess = B.val.val.history.excess ∧
            @auxiliaryBlockExpandedTiles M₀ B.val.val ⊆ @auxiliaryBlockExpandedTiles N₀ (copy B).val ∧
            (auxiliaryPeriodMap M₀ = auxiliaryPeriodMap N₀ →
              @auxiliaryBlockExpandedTiles M₀ B.val.val = @auxiliaryBlockExpandedTiles N₀ (copy B).val) ∧
            AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
              (auxiliaryReference M₀) B.val.val.history.interface (copy B).val.history.interface) ∧
          ∀ m,
            (marks m).2.val =
              (m.val.2.val.subtype (fun B => Sum.inl B ∈ g.support)).map (copy.trans e.toEmbedding) ∧
            auxiliaryLabelClosureTiles U M₀.localEmbedding N (marks m).1 =
              normalizedLabelTiles U s m.val.1 ∧
            U.family.mass (some s') (marks m).1 = U.family.mass (some s) m.val.1 ∧
            ∀ l : ℕ,
              (auxiliaryNormalizedGasData U s' t).objWeight (Sum.inr ⟨Sum.inr (marks m).1, (marks m).2⟩) l =
                (auxiliaryNormalizedGasData U s t).objWeight (Sum.inr ⟨Sum.inr m.val.1, m.val.2⟩) l := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b e Blocks Marks Src
  obtain ⟨copy, marks, hcopy, hmarks⟩ := auxiliaryGas_supportedInteractionMarks_copy_with_labelTrace
    U s h₃M t g hg P hP root hM hWin N hTiles hN height
  exact ⟨copy, marks, hcopy, fun m => ⟨(hmarks m).1, (hmarks m).2.1,
    (hmarks m).2.2.1, (hmarks m).2.2.2.1⟩⟩

end TiltedIsing.Impl.RG
