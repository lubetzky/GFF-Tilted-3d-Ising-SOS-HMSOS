-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarReadout
import all TiltedIsing.Impl.RG.CriticalFlowPeriodizedSeries
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-! # The labelled primitive-order assignments of the canonical planar correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical ENNReal

private theorem nativeUVPlanarRawColor_eq_canonical
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceRGRawColorContraction g r d (fun i => (K i).value) n a x =
      (JetKernel.oneStepColorContraction g r d K).value n a x := by
  by_cases hn : n = d.external
  · subst n
    rw [JetKernel.oneStepColorContraction_value]
    let F := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      d.family g.value (jetKernelOneStepMaskedInput d.family d.mask K)
    change sourceRGRawSector F d.external a x = F a x
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  · simp only [JetKernelOneStepColorDatum.external] at hn
    simp only [sourceRGRawColorContraction, sourceRGRawSector, JetKernel.oneStepColorContraction,
      JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, dite_eq_right hn]

/-- Each colour datum of the exhausted patch series sums the canonical
signed kernels over the antidiagonal of the original ordered primitive
assignments. The map preserves all child labels, including order zero. -/
theorem physicalT3_nativeUVPlanarTaggedColor_eq_canonicalAntidiagonal
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (K : ℕ → JetKernel p) (k : ℕ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3NativeUVPlanarTaggedColor g d (fun j => (K j).value) k n a x =
      ∑ v ∈ Finset.Nat.antidiagonalTuple (r+1) k,
        (JetKernel.oneStepColorContraction g (r+1) d (fun j => K (v j))).value n a x := by
  unfold physicalT3NativeUVPlanarTaggedColor
  apply Finset.sum_bij (fun z _ j => (z j).val)
  · intro z hz
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_filter.mp hz).2
  · intro z _ w _ h
    exact funext (fun j => Fin.ext (congrFun h j))
  · intro v hv
    have hsum := Finset.Nat.mem_antidiagonalTuple.mp hv
    have hb (j : Fin (r+1)) : v j ≤ k :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) (Finset.mem_univ j)).trans_eq hsum
    exact ⟨fun j => ⟨v j,Nat.lt_succ_of_le (hb j)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsum⟩, rfl⟩
  · intro z _
    exact nativeUVPlanarRawColor_eq_canonical g d (fun j => K (z j).val) n a x

/-- On the contracted one-child root, the unique assignment at total
order (k) is precisely primitive order (k) in the canonical kernel. -/
theorem physicalT3_nativeUVPlanarTaggedUnary_eq_canonical
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepCanonicalSelfIndex) (K : ℕ → JetKernel p) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k (.inr (.inl d)) n a x =
      (JetKernel.oneStepCanonicalSelf g d (K k)).value n a x := by
  have hK : (fun j : Fin 1 => K (![k] j)) = (fun _ => K k) := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  simp only [physicalT3NativeUVPlanarTaggedRoot, physicalT3_nativeUVPlanarTaggedColor_eq_canonicalAntidiagonal,
    JetKernel.oneStepCanonicalSelf]
  change (∑ v ∈ Finset.Nat.antidiagonalTuple 1 k,
    (JetKernel.oneStepColorContraction g 1 d.datum (fun j => K (v j))).value n a x) = _
  rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton, hK]

private def nativeUVPlanarAssignments (k : ℕ) : OrderedFieldRoot → Type
  | .inl _ => Unit
  | .inr (.inl _) => Unit
  | .inr (.inr ⟨r,_⟩) => Finset.Nat.antidiagonalTuple (r+2) k

private def nativeUVPlanarTagEquiv [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (k : ℕ) :
    let G := jetKernelCanonicalIntegration (fun _ => g)
    (Σ i : OrderedFieldRoot, nativeUVPlanarAssignments k i) ≃
      {j : ℕ ⊕ JetKernelTreeContractedRootIndex G 0 ℕ //
        physicalT3NativeUVPrimitiveOrder G id j = k} where
  toFun
    | ⟨.inl _, _⟩ => ⟨.inl k,rfl⟩
    | ⟨.inr (.inl d), _⟩ => ⟨.inr (.inl (d,k)),rfl⟩
    | ⟨.inr (.inr ⟨r,d⟩), v⟩ =>
      let v : Finset.Nat.antidiagonalTuple (r+2) k := v
      ⟨.inr (.inr ⟨r,d,v.val⟩),Finset.Nat.mem_antidiagonalTuple.mp v.property⟩
  invFun
    | ⟨.inl _, _⟩ => ⟨.inl (),()⟩
    | ⟨.inr (.inl (d,_)), _⟩ => ⟨.inr (.inl d),()⟩
    | ⟨.inr (.inr ⟨r,d,v⟩), hv⟩ => ⟨.inr (.inr ⟨r,d⟩),
        ⟨v,Finset.Nat.mem_antidiagonalTuple.mpr hv⟩⟩
  left_inv := by
    rintro ⟨_ | (_ | ⟨r,d⟩),v⟩
    · cases v
      rfl
    · cases v
      rfl
    · rfl
  right_inv := by
    rintro ⟨j | (⟨d,j⟩ | ⟨r,d,v⟩),hj⟩
    · change j = k at hj
      subst j
      rfl
    · change j = k at hj
      subst j
      rfl
    · rfl

private theorem nativeUVPlanarTaggedRoot_eq_assignmentSum [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → JetKernel p) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (i : OrderedFieldRoot) :
    let G := jetKernelCanonicalIntegration (fun _ => g)
    let term := untrimmedRootTerms G 0 K 1
    let e := nativeUVPlanarTagEquiv g k
    physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k i n a x =
      ∑' v : nativeUVPlanarAssignments k i, (term (e ⟨i,v⟩).val).value n a x := by
  intro G term e
  rcases i with u | (d | ⟨r,d⟩)
  · cases u
    change (K k).value n a x = ∑' _ : Unit, ((K k).normalize 1).value n a x
    simp only [tsum_fintype, Fintype.sum_unique, JetKernel.normalize, inv_one, one_pow, one_mul]
  · rw [physicalT3_nativeUVPlanarTaggedUnary_eq_canonical]
    let Z := JetKernel.oneStepCanonicalSelf g d (K k)
    change Z.value n a x = ∑' _ : Unit, (Z.normalize 1).value n a x
    simp only [tsum_fintype, Fintype.sum_unique, JetKernel.normalize, inv_one, one_pow, one_mul]
  · simp only [physicalT3NativeUVPlanarTaggedRoot, physicalT3_nativeUVPlanarTaggedColor_eq_canonicalAntidiagonal]
    rw [Finset.mul_sum]
    let Z (v : Fin (r+2) → ℕ) :=
      (JetKernel.oneStepColorContraction g (r+2) d (fun j => K (v j))).smul
        (((r+2).factorial : ℂ)⁻¹)
    change (∑ v ∈ Finset.Nat.antidiagonalTuple (r+2) k, (Z v).value n a x) =
      ∑' v : Finset.Nat.antidiagonalTuple (r+2) k, ((Z v.val).normalize 1).value n a x
    simp only [JetKernel.normalize, inv_one, one_pow, one_mul, tsum_fintype]
    exact (Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple (r+2) k)
      (fun v => (Z v).value n a x)).symm

/-- The primitive-order root sum of the exhausted patches is the
same signed sum as the canonical corrected endpoint restricted to
that order. The reindexing only restores the original labelled outer
assignments on each branching datum. -/
theorem physicalT3_nativeUVPlanarTaggedRoots_eq_canonicalFiber_of_summable [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → JetKernel p) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let G := jetKernelCanonicalIntegration (fun _ => g)
    let term := untrimmedRootTerms G 0 K 1
    let J := {j : ℕ ⊕ JetKernelTreeContractedRootIndex G 0 ℕ //
      physicalT3NativeUVPrimitiveOrder G id j = k}
    Summable (fun j : J => (term j.val).value n a x) →
    (∑' i, physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k i n a x) =
      ∑' j : J, (term j.val).value n a x := by
  intro G term J h
  let e := nativeUVPlanarTagEquiv g k
  let f (j : J) := (term j.val).value n a x
  have h' : Summable (f ∘ e) := h.comp_injective e.injective
  change (∑' i, physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k i n a x) = ∑' j, f j
  rw [← e.tsum_eq f]
  change _ = ∑' u, (f ∘ e) u
  rw [h'.tsum_sigma' (fun i => h'.sigma_factor i)]
  apply tsum_congr
  intro i
  exact nativeUVPlanarTaggedRoot_eq_assignmentSum g K k n a x i

/-- On a pinned receiving coordinate the signed image sums of the
tagged planar roots are the periodized canonical terms on exactly
the same primitive-order fibre. The characters are applied before
permuting the image and root sums. -/
theorem physicalT3_nativeUVPlanarTaggedImages_eq_canonicalFiber_of_summable [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → JetKernel p) (k n : ℕ)
    (Γ : AddSubgroup Pt) (a : Fin (n+2) → JetLeg)
    (τ : Fin (n+1) → AddChar Γ ℂ) (q : Fin (n+1) → Pt ⧸ Γ) :
    let G := jetKernelCanonicalIntegration (fun _ => g)
    let term := untrimmedRootTerms G 0 K 1
    let J := {j : ℕ ⊕ JetKernelTreeContractedRootIndex G 0 ℕ //
      physicalT3NativeUVPrimitiveOrder G id j = k}
    let x (γ : Fin (n+1) → Γ) : Fin (n+2) → Pt :=
      @Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,γ))
    let phase (γ : Fin (n+1) → Γ) := ∏ i, τ i (γ i)
    Summable (fun u : (Fin (n+1) → Γ) × J => (term u.2.val).value (n+2) a (x u.1)) →
    Summable (fun u : (Fin (n+1) → Γ) × J => phase u.1 * (term u.2.val).value (n+2) a (x u.1)) →
    Summable (fun u : (Fin (n+1) → Γ) × OrderedFieldRoot =>
      phase u.1 * physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k u.2 (n+2) a (x u.1)) →
    (∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
      phase u.1 * physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k u.2 (n+2) a (x u.1)) =
    ∑' j : J, (term j.val).periodizedRelativeRow Γ (n+1) a τ q := by
  intro G term J x phase h hphase hTag
  rw [hTag.tsum_prod]
  calc
    _ = ∑' γ, ∑' j : J, phase γ * (term j.val).value (n+2) a (x γ) := by
      apply tsum_congr
      intro γ
      dsimp only
      rw [tsum_mul_left, tsum_mul_left, physicalT3_nativeUVPlanarTaggedRoots_eq_canonicalFiber_of_summable]
      exact h.prod_factor γ
    _ = _ := by
      rw [← hphase.tsum_prod]
      let f (u : (Fin (n+1) → Γ) × J) := phase u.1 * (term u.2.val).value (n+2) a (x u.1)
      rw [← (Equiv.prodComm J (Fin (n+1) → Γ)).tsum_eq f]
      exact (hphase.comp_injective (Equiv.prodComm J (Fin (n+1) → Γ)).injective).tsum_prod

private theorem nativeUVPlanarPinnedImages_norm_summable
    {J I : Type*} {p : Fin 2 → ℝ × ℝ} (term : J → JetKernel p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hNorm : (∑' j, (term j).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n+2) → JetLeg) (Γ : AddSubgroup Pt) (q : Fin (n+1) → Pt ⧸ Γ)
    (e : I → J) (he : Function.Injective e) :
    Summable (fun u : (Fin (n+1) → Γ) × I => ‖(term (e u.2)).value (n+2) a
      (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))‖) := by
  let anchor (γ : Fin (n+1) → Γ) :=
    jetAnchoredTailEquiv (n+1) (finiteVolumeRelativeImageEquiv Γ _ (q,γ))
  have hAnchor : Function.Injective anchor := fun _ _ h =>
    congrArg Prod.snd ((finiteVolumeRelativeImageEquiv Γ _).injective
      ((jetAnchoredTailEquiv _).injective h))
  let embed (u : (Fin (n+1) → Γ) × I) : J × RGAnchoredPositionTuple (n+1) :=
    (e u.2, anchor u.1)
  have hEmbed : Function.Injective embed := by
    intro u v h
    exact Prod.ext (hAnchor (congrArg Prod.snd h)) (he (congrArg Prod.fst h))
  let f (u : J × RGAnchoredPositionTuple (n+1)) := ‖(term u.1).value (n+2) a u.2.val‖
  change Summable (f ∘ embed)
  have hf : Summable f := finiteVolumeBBF_jointPinnedSummable term κ ρ s hκ hρ hs hNorm n a
  exact hf.comp_injective hEmbed

/-- The finite absolute norm of the canonical planar root series supplies
all summability needed to periodize a single primitive order. The signed
values and their leg characters are retained when the series is regrouped. -/
theorem physicalT3_nativeUVPlanarTaggedImages_eq_canonicalFiber_of_rootNorm [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → JetKernel p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (k n : ℕ)
    (Γ : AddSubgroup Pt) (a : Fin (n+2) → JetLeg)
    (τ : Fin (n+1) → AddChar Γ ℂ) (hτ : ∀ j γ, ‖τ j γ‖ = 1)
    (q : Fin (n+1) → Pt ⧸ Γ) :
    let G := jetKernelCanonicalIntegration (fun _ => g)
    let term := untrimmedRootTerms G 0 K 1
    let J := {j : ℕ ⊕ JetKernelTreeContractedRootIndex G 0 ℕ //
      physicalT3NativeUVPrimitiveOrder G id j = k}
    (∑' j, (term j).normAt κ ρ s) < ⊤ →
    (∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
      (∏ j, τ j (u.1 j)) * physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value) k u.2
        (n+2) a (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))) =
    ∑' j : J, (term j.val).periodizedRelativeRow Γ (n+1) a τ q := by
  intro G term J hNorm
  let x (γ : Fin (n+1) → Γ) : Fin (n+2) → Pt :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q,γ))
  let phase (γ : Fin (n+1) → Γ) := ∏ j, τ j (γ j)
  have hPhase γ : ‖phase γ‖ = 1 := by simp [phase, norm_prod, hτ]
  let f (u : (Fin (n+1) → Γ) × J) := (term u.2.val).value (n+2) a (x u.1)
  have hAbs : Summable (fun u => ‖f u‖) :=
    nativeUVPlanarPinnedImages_norm_summable term hκ hρ hs hNorm n a Γ q
      (Subtype.val : J → _) Subtype.val_injective
  have hTwisted : Summable (fun u : (Fin (n+1) → Γ) × J => phase u.1 * f u) := by
    apply Summable.of_norm
    exact hAbs.congr (fun u => by rw [norm_mul, hPhase, one_mul])
  apply physicalT3_nativeUVPlanarTaggedImages_eq_canonicalFiber_of_summable g K k n Γ a τ q
    hAbs.of_norm hTwisted
  let W := (Fin (n+1) → Γ) × OrderedFieldRoot
  let e := nativeUVPlanarTagEquiv g k
  let embed (u : Σ w : W, nativeUVPlanarAssignments k w.2) :
      (Fin (n+1) → Γ) × J := (u.1.1, e ⟨u.1.2,u.2⟩)
  have hEmbed : Function.Injective embed := by
    rintro ⟨⟨γ,i⟩,v⟩ ⟨⟨δ,j⟩,w⟩ h
    have hh := e.injective (congrArg Prod.snd h)
    have hγ : γ = δ := congrArg Prod.fst h
    subst δ
    exact congrArg (fun t : Σ i, nativeUVPlanarAssignments k i =>
      (⟨(γ,t.1), t.2⟩ : Σ w : W, nativeUVPlanarAssignments k w.2)) hh
  have hGrouped := (summable_sigma_of_nonneg (fun u => norm_nonneg (f (embed u)))).mp
    (hAbs.comp_injective hEmbed)
  apply Summable.of_norm
  refine hGrouped.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
  change ‖phase u.1 * physicalT3NativeUVPlanarTaggedRoot g (fun j => (K j).value)
    k u.2 (n+2) a (x u.1)‖ ≤ _
  rw [norm_mul, hPhase, one_mul, nativeUVPlanarTaggedRoot_eq_assignmentSum]
  exact norm_tsum_le_tsum_norm (hGrouped.1 u)

end TiltedIsing.Impl.RG.Packet3
