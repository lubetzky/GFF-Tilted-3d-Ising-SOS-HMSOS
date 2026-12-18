-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceLawTranslation
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
public import TiltedIsing.Impl.Transfer.PhysicalInterfacePartitionIdentity
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceJointLaw

/-! # Rooted physical-interface sampling and stationarity

The perturbed diagonal-history law, horizontal-face conditioning, and
translation stationarity in the proof of Proposition 6.19 [`prop:physical-interface-law`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical BigOperators ENNReal

/-! The diagonal carrier is the complete history fiber over a matching. Its atoms carry the
actual contact-perturbed interface weight, not the U-free SOS weight. -/

/-- Perturbed diagonal histories with their matching-indexed interface fiber. -/
abbrev PhysicalInterfaceDiagonalHistory (n Θ₁ Θ₂ : ℕ+) :=
  Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, PhysicalInterfaceMatchingHistoryFiber M

/-- Two unrooted physical interfaces are in the same diagonal history orbit
when they differ by a common cubic translate. -/
def physicalInterfaceDiagonalHistorySetoid (n Θ₁ Θ₂ : ℕ+) :
    Setoid (UnboundedBubbleFreeInterface n Θ₁ Θ₂) where
  r I J := ∃ k : ℤ, J = physicalInterfaceDiagonalAction k I
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro I
      exact ⟨0, by simp [physicalInterfaceDiagonalAction,
        physicalInterfaceCubeTranslateAction_zero]⟩
    · intro I J h
      obtain ⟨k, rfl⟩ := h
      refine ⟨-k, ?_⟩
      simp only [physicalInterfaceDiagonalAction]
      rw [physicalInterfaceCubeTranslateAction_add]
      have hk : (-k,-k,-k) + (k,k,k) = (0,0,0) := by ext <;> simp
      rw [hk, physicalInterfaceCubeTranslateAction_zero]
    · intro I J K hIJ hJK
      obtain ⟨k, rfl⟩ := hIJ
      obtain ⟨l, rfl⟩ := hJK
      refine ⟨l+k, ?_⟩
      simp only [physicalInterfaceDiagonalAction]
      rw [physicalInterfaceCubeTranslateAction_add]
      congr 1

/-- The diagonal quotient of complete physical interface histories. -/
abbrev PhysicalInterfaceDiagonalOrbit (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (physicalInterfaceDiagonalHistorySetoid n Θ₁ Θ₂)

/-- The diagonal strip selects exactly one complete interface history from
each diagonal orbit. -/
def physicalInterfaceDiagonalStripOrbitEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceDiagonalOrbit n Θ₁ Θ₂ := by
  let V := fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I
  let d : ℤ := (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hv (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      V (physicalInterfaceDiagonalAction k I) = V I + d*k := by
    have h := physicalInterfaceThirdStageVolume_cubeTranslateDiagonal I k
    dsimp [V,d,physicalInterfaceDiagonalAction] at h ⊢
    push_cast at h ⊢
    linarith
  apply Equiv.ofBijective (fun I => Quotient.mk _ I.1)
  constructor
  · intro I J h
    obtain ⟨k,hk⟩ := Quotient.exact h
    have hvol : V J.1 = V I.1 + d*k := by rw [hk,hv]
    have hI := I.2
    have hJ := J.2
    have hk0 : k = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hkneg | hkpos
      · have hkm : k ≤ -1 := by omega
        have hmul := mul_le_mul_of_nonneg_left hkm hd.le
        nlinarith
      · have hkp : 1 ≤ k := by omega
        have hmul := mul_le_mul_of_nonneg_left hkp hd.le
        nlinarith
    subst k
    apply Subtype.ext
    exact (physicalInterfaceCubeTranslateAction_zero I.1).symm.trans hk.symm
  · intro q
    induction q using Quotient.inductionOn with
    | h I =>
      let k : ℤ := -(V I / d)
      have hstrip : 0 ≤ V (physicalInterfaceDiagonalAction k I) ∧
          V (physicalInterfaceDiagonalAction k I) < d := by
        rw [hv]
        have hmod := Int.emod_add_mul_ediv (V I) d
        have h0 := Int.emod_nonneg (V I) hd.ne'
        have h1 := Int.emod_lt_of_pos (V I) hd
        dsimp [k]
        constructor <;> nlinarith
      refine ⟨⟨physicalInterfaceDiagonalAction k I,hstrip⟩, ?_⟩
      exact Quotient.sound ⟨-k, by
        change I = physicalInterfaceDiagonalAction (-k)
          (physicalInterfaceDiagonalAction k I)
        simp only [physicalInterfaceDiagonalAction]
        rw [physicalInterfaceCubeTranslateAction_add]
        have hk : (-k,-k,-k) + (k,k,k) = (0,0,0) := by ext <;> simp
        rw [hk, physicalInterfaceCubeTranslateAction_zero]⟩

/-- The matching-indexed diagonal history identifies with its unique
volume-strip representative. -/
def physicalInterfaceDiagonalHistoryOrbit (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ ≃
      PhysicalInterfaceDiagonalOrbit n Θ₁ Θ₂ :=
  (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).symm.trans
    (physicalInterfaceDiagonalStripOrbitEquiv n Θ₁ Θ₂)

/-- The actual interface stored in a diagonal history. -/
def physicalInterfaceDiagonalHistoryInterface {n Θ₁ Θ₂ : ℕ+}
    (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    UnboundedBubbleFreeInterface n Θ₁ Θ₂ := D.2.2.1

/-- Lift the interface in a common-root history by the vertical shift that
puts its final reference face at the origin. This is the interface carried by
the diagonal horizontal-face event. -/
def physicalInterfaceCommonRootEventInterface {n Θ₁ Θ₂ : ℕ+}
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
  physicalInterfaceVerticalAction
    (-physicalSosFinalHeight
      ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1).1 0) P.2.1

/-- The face-rooted interface has the face-rooted final reference of its
common-root history. -/
theorem physicalInterfaceCommonRootEventInterface_image {n Θ₁ Θ₂ : ℕ+}
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    (physicalInterfaceCommonRootEventInterface P).image =
      sosSpin (physicalSosFinalHeight P.1.1) := by
  let S := (physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1
  let I := P.2.1
  have hheight : physicalInterfaceThirdStageHeight I = S.1 := by
    have h := P.2.2
    have hcol := congrArg TiltedIsing.columnHeight h
    have hcolumn : TiltedIsing.columnHeight
        (sosSpin (physicalSosRootCylinder S).1) = S.1 := by
      change TiltedIsing.columnHeight (sosSpin S.1) = S.1
      funext x
      rw [← charge_column_eq_columnHeight]
      change charge (fun j : ℤ => decide (j < S.1 x)) = S.1 x
      exact charge_graphColumn _
    change TiltedIsing.columnHeight (tetris 2 I.1) = _
    rw [hcolumn] at hcol
    exact hcol
  have hPalmEq : physicalSosPalmCommonRoot S = P.1 :=
    (physicalSosPalmSectionEquiv n Θ₁ Θ₂).apply_symm_apply P.1
  let H : PhysicalSosHeightClass n Θ₁ Θ₂ := ⟨S.1, S.2.2⟩
  have hPalmStage : P.1.1 =
      physicalHmsosTranslate (0,0,-physicalSosFinalHeight S.1 0) S.1 := by
    have h := congrArg (fun Q : PhysicalSosPalmSection n Θ₁ Θ₂ => Q.1.1) hPalmEq
    change physicalHmsosTranslate (0,0,-physicalSosFinalHeight S.1 0) S.1 = P.1.1 at h
    exact h.symm
  have hPalm : physicalSosFinalHeight P.1.1 =
      physicalHmsosTranslate (0,0,-physicalSosFinalHeight S.1 0)
        (physicalSosFinalHeight S.1) := by
    rw [hPalmStage]
    exact physicalSosFinal_translate H (0,0,-physicalSosFinalHeight S.1 0)
  have hV (k : ℤ) (J : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      physicalInterfaceVerticalAction k J =
        physicalInterfaceCubeTranslateAction (0,0,k) J := by
    apply Subtype.ext
    rfl
  have hspin (h : Square → ℤ) (k : ℤ) :
      physicalInterfaceCubeTranslate (0,0,k) (sosSpin h) =
        sosSpin (physicalHmsosTranslate (0,0,k) h) := by
    funext c
    simp only [physicalInterfaceCubeTranslate, sosSpin, physicalHmsosTranslate,
      Prod.sub_def, sub_zero]
    have he : c.2.2 - k < h (c.1,c.2.1) ↔
        c.2.2 < h (c.1,c.2.1) + k := by omega
    by_cases hh : c.2.2 - k < h (c.1,c.2.1)
    · have hh' := he.mp hh
      simp [hh, hh']
    · have hh' : ¬ c.2.2 < h (c.1,c.2.1) + k := fun hh' => hh (he.mpr hh')
      simp [hh, hh']
  change (physicalInterfaceVerticalAction
      (-physicalSosFinalHeight S.1 0) I).image = _
  rw [hV, physicalInterfaceImage_cubeTranslate,
    physicalInterfaceImage_eq_sosSpin_final I, hheight,
    hspin]
  exact congrArg sosSpin hPalm.symm

/-- The face-rooted interface retains the full first SOS surface of its
common-root history. -/
theorem physicalInterfaceCommonRootEventInterface_height {n Θ₁ Θ₂ : ℕ+}
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    physicalInterfaceThirdStageHeight (physicalInterfaceCommonRootEventInterface P) =
      P.1.1 := by
  let S := (physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1
  let I := P.2.1
  have hheight : physicalInterfaceThirdStageHeight I = S.1 := by
    have h := P.2.2
    have hcol := congrArg TiltedIsing.columnHeight h
    have hcolumn : TiltedIsing.columnHeight
        (sosSpin (physicalSosRootCylinder S).1) = S.1 := by
      change TiltedIsing.columnHeight (sosSpin S.1) = S.1
      funext x
      rw [← charge_column_eq_columnHeight]
      change charge (fun j : ℤ => decide (j < S.1 x)) = S.1 x
      exact charge_graphColumn _
    change TiltedIsing.columnHeight (tetris 2 I.1) = _
    rw [hcolumn] at hcol
    exact hcol
  have hPalmEq : physicalSosPalmCommonRoot S = P.1 :=
    (physicalSosPalmSectionEquiv n Θ₁ Θ₂).apply_symm_apply P.1
  have hPalmStage : P.1.1 =
      physicalHmsosTranslate (0,0,-physicalSosFinalHeight S.1 0) S.1 := by
    have h := congrArg (fun Q : PhysicalSosPalmSection n Θ₁ Θ₂ => Q.1.1) hPalmEq
    change physicalHmsosTranslate (0,0,-physicalSosFinalHeight S.1 0) S.1 = P.1.1 at h
    exact h.symm
  rw [physicalInterfaceCommonRootEventInterface,
    physicalInterfaceThirdStageHeight_vertical, hheight]
  exact hPalmStage.symm

private theorem physicalInterface_faceRootDiagonalShift_eq_zero
    {n Θ₁ Θ₂ : ℕ+} (S : PhysicalSosHeightClass n Θ₁ Θ₂)
    (hface : physicalSosFinalHeight S.1 0 = 0) (k : ℤ)
    (hshift : physicalSosFinalHeight
      (physicalHmsosTranslate (k,k,k) S.1) 0 = 0) : k = 0 := by
  let f : ℤ → ℤ := fun z =>
    physicalSosFinalHeight (physicalHmsosTranslate (z,z,z) S.1) 0
  have hzero : physicalSosFinalHeight
      (physicalHmsosTranslate (0,0,0) S.1) 0 = physicalSosFinalHeight S.1 0 := by
    rw [physicalSosFinal_translate S (0,0,0)]
    simp only [physicalHmsosTranslate, Prod.fst_zero, Prod.snd_zero,
      zero_sub, add_zero, neg_zero]
    change physicalSosFinalHeight S.1 (0,0) = physicalSosFinalHeight S.1 0
    exact congrArg (physicalSosFinalHeight S.1) (by ext <;> simp)
  have hf : f k = f 0 := by
    dsimp [f]
    change physicalSosFinalHeight (physicalHmsosTranslate (k,k,k) S.1) 0 =
      physicalSosFinalHeight (physicalHmsosTranslate (0,0,0) S.1) 0
    rw [hshift, hzero]
    exact hface.symm
  exact (physicalSosFinal_diagonal_strictMono S).injective hf

/-- A diagonal orbit contains at most one interface history with a horizontal
reference face at height zero. -/
theorem physicalInterfaceCommonRootEventInterface_orbit_injective {n Θ₁ Θ₂ : ℕ+}
    {P Q : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂}
    (h : Quotient.mk (physicalInterfaceDiagonalHistorySetoid n Θ₁ Θ₂)
        (physicalInterfaceCommonRootEventInterface P) =
      Quotient.mk (physicalInterfaceDiagonalHistorySetoid n Θ₁ Θ₂)
        (physicalInterfaceCommonRootEventInterface Q)) : P = Q := by
  obtain ⟨k, hk⟩ := Quotient.exact h
  have hh := congrArg physicalInterfaceThirdStageHeight hk
  simp only [physicalInterfaceDiagonalAction,
    physicalInterfaceThirdStageHeight_cubeTranslate] at hh
  rw [
    physicalInterfaceCommonRootEventInterface_height,
    physicalInterfaceCommonRootEventInterface_height] at hh
  have hfk : physicalSosFinalHeight
      (physicalHmsosTranslate (k,k,k) P.1.1.1) 0 = 0 := by
    rw [← hh]
    exact Q.1.2
  have hk0 := physicalInterface_faceRootDiagonalShift_eq_zero
    P.1.1 P.1.2 k hfk
  have hface : physicalInterfaceCommonRootEventInterface P =
      physicalInterfaceCommonRootEventInterface Q := by
    rw [hk0] at hk
    simpa [physicalInterfaceDiagonalAction, physicalInterfaceCubeTranslateAction_zero]
      using hk.symm
  have hbase : P.1.1 = Q.1.1 := by
    have hb := congrArg physicalInterfaceThirdStageHeight hface
    rw [physicalInterfaceCommonRootEventInterface_height,
      physicalInterfaceCommonRootEventInterface_height] at hb
    apply Subtype.ext
    exact hb
  have hPalm : P.1 = Q.1 := by
    apply Subtype.ext
    exact hbase
  let kp : ℤ := -physicalSosFinalHeight
    ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1).1 0
  have hkpq : -physicalSosFinalHeight
      ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm Q.1).1 0 = kp := by
    dsimp [kp]
    rw [hPalm]
  have hinterface : P.2.1 = Q.2.1 := by
    have h := congrArg (physicalInterfaceVerticalAction (-kp)) hface
    simp only [physicalInterfaceCommonRootEventInterface, hkpq] at h
    rw [physicalInterfaceVerticalAction_comp, neg_add_cancel,
      physicalInterfaceVerticalAction_zero,
      physicalInterfaceVerticalAction_comp, neg_add_cancel,
      physicalInterfaceVerticalAction_zero] at h
    exact h
  cases P with
  | mk p i =>
    cases Q with
    | mk q j =>
      dsimp at hPalm hinterface
      subst q
      apply congrArg (Sigma.mk p)
      exact Subtype.ext hinterface

/-- A diagonal history has the horizontal reference-face event if its diagonal
orbit has a representative in the common-rooted history carrier. -/
def physicalInterfaceDiagonalHorizontalFaceEvent {n Θ₁ Θ₂ : ℕ+}
    (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) : Prop :=
  ∃ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
    physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D =
      Quotient.mk _ (physicalInterfaceCommonRootEventInterface P)

/-- Select the unique volume-strip representative of a common-rooted physical
history. -/
def physicalInterfaceDiagonalCommonRootSection {n Θ₁ Θ₂ : ℕ+}
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ :=
  physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂
    ((physicalInterfaceDiagonalStripOrbitEquiv n Θ₁ Θ₂).symm
      (Quotient.mk _ (physicalInterfaceCommonRootEventInterface P)))

/-- The common-root section lands in the actual horizontal-face event. -/
theorem physicalInterfaceDiagonalCommonRootSection_event {n Θ₁ Θ₂ : ℕ+}
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHorizontalFaceEvent
      (physicalInterfaceDiagonalCommonRootSection P) := by
  refine ⟨P, ?_⟩
  simp [physicalInterfaceDiagonalHistoryOrbit,
    physicalInterfaceDiagonalCommonRootSection,
    Equiv.apply_symm_apply]

/-- The diagonal histories whose orbit has a horizontal reference face at
height zero. -/
abbrev PhysicalInterfaceDiagonalHorizontalFaceCarrier (n Θ₁ Θ₂ : ℕ+) :=
  {D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ //
    physicalInterfaceDiagonalHorizontalFaceEvent D}

/-- Common-rooted histories are exactly the horizontal-face event in the
diagonal carrier. -/
def physicalInterfaceDiagonalCommonRootSectionEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ ≃
      PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂ := by
  apply Equiv.ofBijective
    (fun P => ⟨physicalInterfaceDiagonalCommonRootSection P,
      physicalInterfaceDiagonalCommonRootSection_event P⟩)
  constructor
  · intro P Q h
    apply physicalInterfaceCommonRootEventInterface_orbit_injective
    have hsec := congrArg Subtype.val h
    have hP : physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂
        (physicalInterfaceDiagonalCommonRootSection P) =
          Quotient.mk (physicalInterfaceDiagonalHistorySetoid n Θ₁ Θ₂)
            (physicalInterfaceCommonRootEventInterface P) := by
      simp [physicalInterfaceDiagonalHistoryOrbit,
        physicalInterfaceDiagonalCommonRootSection,
        physicalInterfaceDiagonalMatchingHistoryEquiv, Equiv.trans_apply]
    have hQ : physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂
        (physicalInterfaceDiagonalCommonRootSection Q) =
          Quotient.mk (physicalInterfaceDiagonalHistorySetoid n Θ₁ Θ₂)
            (physicalInterfaceCommonRootEventInterface Q) := by
      simp [physicalInterfaceDiagonalHistoryOrbit,
        physicalInterfaceDiagonalCommonRootSection,
        physicalInterfaceDiagonalMatchingHistoryEquiv, Equiv.trans_apply]
    calc
      Quotient.mk _ (physicalInterfaceCommonRootEventInterface P) =
          physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂
            (physicalInterfaceDiagonalCommonRootSection P) := hP.symm
      _ = physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂
          (physicalInterfaceDiagonalCommonRootSection Q) := congrArg _ hsec
      _ = Quotient.mk _ (physicalInterfaceCommonRootEventInterface Q) := hQ
  · rintro ⟨D,hD⟩
    obtain ⟨P,hP⟩ := hD
    refine ⟨P, Subtype.ext ?_⟩
    apply (physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂).injective
    calc
      physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂
          (physicalInterfaceDiagonalCommonRootSection P) =
        Quotient.mk _ (physicalInterfaceCommonRootEventInterface P) := by
          simp [physicalInterfaceDiagonalHistoryOrbit,
            physicalInterfaceDiagonalCommonRootSection,
            physicalInterfaceDiagonalMatchingHistoryEquiv, Equiv.trans_apply]
      _ = physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D := hP.symm

/-- The source weight `e^{-βE+U}` on a diagonal history. -/
def physicalInterfaceDiagonalHistoryWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (P : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) : ℝ≥0∞ :=
  interfacePerturbedWeight U β hn P.1.1 P.1.2 P.2.2.1

private theorem physicalInterfaceCommonRootHistoryEquiv_interface
    {n Θ₁ Θ₂ : ℕ+} (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    ((physicalInterface_commonRootHistoryEquiv
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1 = P.2.1 := by
  rfl

/-- The event section preserves the source perturbed interface weight. Its
matching-indexed weight is moved to the fixed reference by same-cylinder
invariance, then across the diagonal orbit by translation invariance. -/
theorem physicalInterfaceDiagonalHistoryWeight_commonRootSection
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHistoryWeight U β hn
      (physicalInterfaceDiagonalCommonRootSection P) =
      physicalInterfaceCommonRootWeight U β hn φ hφ P := by
  let D := physicalInterfaceDiagonalCommonRootSection P
  let I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ := D.2.2.1
  have hOrbit : physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D =
      Quotient.mk (physicalInterfaceDiagonalHistorySetoid n Θ₁ Θ₂)
        (physicalInterfaceCommonRootEventInterface P) := by
    simp [D, physicalInterfaceDiagonalHistoryOrbit,
      physicalInterfaceDiagonalCommonRootSection,
      physicalInterfaceDiagonalMatchingHistoryEquiv, Equiv.trans_apply]
  obtain ⟨k,hk⟩ := Quotient.exact hOrbit
  let R := (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).symm D
  have hRD := (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).apply_symm_apply D
  have hrep : R.1 = I := by
    have h := congrArg (fun X : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ =>
      X.2.2.1) hRD
    change R.1 = I at h
    exact h
  have hk' : physicalInterfaceCommonRootEventInterface P =
      physicalInterfaceCubeTranslateAction (k,k,k) R.1 := by
    simpa [physicalInterfaceDiagonalAction] using hk
  have hweightOrbit :
      interfacePerturbedWeight U β hn φ hφ I =
        interfacePerturbedWeight U β hn φ hφ
          (physicalInterfaceCommonRootEventInterface P) := by
    have horbit := physicalInterfacePerturbedWeight_cubeTranslate
      U β hn φ hφ R.1 (k,k,k)
    calc
      interfacePerturbedWeight U β hn φ hφ I =
          interfacePerturbedWeight U β hn φ hφ R.1 := by
            rw [← hrep]
      _ = interfacePerturbedWeight U β hn φ hφ
          (physicalInterfaceCubeTranslateAction (k,k,k) R.1) := horbit.symm
      _ = interfacePerturbedWeight U β hn φ hφ
          (physicalInterfaceCommonRootEventInterface P) := by rw [← hk']
  unfold physicalInterfaceDiagonalHistoryWeight
  calc
    interfacePerturbedWeight U β hn D.1.1 D.1.2 D.2.2.1 =
        interfacePerturbedWeight U β hn φ hφ I :=
      physicalInterfacePerturbedWeight_matchingInvariant U β hn φ D.1.1 hφ D.1.2 I
    _ = interfacePerturbedWeight U β hn φ hφ
        (physicalInterfaceCommonRootEventInterface P) := hweightOrbit
    _ = interfacePerturbedWeight U β hn φ hφ P.2.1 := by
      rw [physicalInterfaceCommonRootEventInterface,
        physicalInterfacePerturbedWeight_vertical]
    _ = physicalInterfaceCommonRootWeight U β hn φ hφ P := by
      simp [physicalInterfaceCommonRootWeight,
        physicalInterfaceCommonRootHistoryEquiv_interface]

/-- Partition of the actual perturbed diagonal-history law. -/
def physicalInterfaceDiagonalHistoryPartitionENN {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) : ℝ≥0∞ :=
  ∑' P : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
    physicalInterfaceDiagonalHistoryWeight U β hn P

/-- Total weight of the horizontal-reference-face event inside the diagonal-history law. -/
def physicalInterfaceDiagonalHorizontalFaceMassENN {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) : ℝ≥0∞ :=
  ∑' D : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
    physicalInterfaceDiagonalHistoryWeight U β hn D.1

/-- Probability of the horizontal-reference-face event in the perturbed diagonal law. -/
def physicalInterfaceDiagonalHorizontalFaceProbabilityENN {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) : ℝ≥0∞ :=
  physicalInterfaceDiagonalHorizontalFaceMassENN U β hn φ hφ /
    physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn

/-- Event-restricted expectation under the diagonal law, with the common-root
observable pulled back along the diagonal event section. -/
def physicalInterfaceDiagonalHorizontalFaceExpectationENN {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' D : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
    physicalInterfaceDiagonalHistoryWeight U β hn D.1 *
      g ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm D)) /
    physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn

/-- Reindexing the diagonal-carrier face event recovers the common-root sum. -/
private theorem physicalInterfaceDiagonalHorizontalFaceMassENN_eq_rootPartition
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHorizontalFaceMassENN U β hn φ hφ =
      physicalInterfaceRootPartitionENN U β hn φ hφ := by
  let e := physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂
  unfold physicalInterfaceDiagonalHorizontalFaceMassENN
  calc
    _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceDiagonalHistoryWeight U β hn (e P).1 :=
          (e.tsum_eq (fun D => physicalInterfaceDiagonalHistoryWeight U β hn D.1)).symm
    _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootWeight U β hn φ hφ P := by
          apply tsum_congr
          intro P
          exact physicalInterfaceDiagonalHistoryWeight_commonRootSection U β hn φ hφ P
    _ = physicalInterfaceRootPartitionENN U β hn φ hφ :=
          physicalInterfaceCommonRoot_partition_eq U β hn φ hφ

/-- Reindexing the diagonal-carrier event observable recovers the common-root numerator. -/
private theorem physicalInterfaceDiagonalHorizontalFaceNumeratorENN_eq_commonRoot
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞) :
    (∑' D : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
      physicalInterfaceDiagonalHistoryWeight U β hn D.1 *
        g ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm D)) =
      ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootWeight U β hn φ hφ P * g P := by
  let e := physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂
  calc
    _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceDiagonalHistoryWeight U β hn (e P).1 *
          g (e.symm (e P)) := (e.tsum_eq (fun D =>
            physicalInterfaceDiagonalHistoryWeight U β hn D.1 * g (e.symm D))).symm
    _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootWeight U β hn φ hφ P * g P := by
          apply tsum_congr
          intro P
          rw [Equiv.symm_apply_apply]
          change physicalInterfaceDiagonalHistoryWeight U β hn
              (physicalInterfaceDiagonalCommonRootSection P) * g P = _
          rw [physicalInterfaceDiagonalHistoryWeight_commonRootSection]

/-- Translate the interface underlying a common-root history and then reroot the whole history. -/
def physicalInterfaceCommonRootPhysicalTranslate {n Θ₁ Θ₂ : ℕ+}
    (v : TiltedIsing.Impl.Tetris.Cube) (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
  physicalInterface_commonRootHistoryEquiv
    (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction v
      ((physicalInterface_commonRootHistoryEquiv
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1))

/-- Physical translation followed by vertical rerooting acts bijectively on rooted interfaces.
The inverse translates by the opposite vector and reroots again. -/
def physicalInterfaceRootPhysicalTranslateEquiv {n Θ₁ Θ₂ : ℕ+}
    (v : TiltedIsing.Impl.Tetris.Cube) :
    PhysicalInterfaceRoot n Θ₁ Θ₂ ≃ PhysicalInterfaceRoot n Θ₁ Θ₂ where
  toFun I := physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction v I.1)
  invFun I := physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction (-v) I.1)
  left_inv I := by
    apply Subtype.ext
    change (physicalInterfaceRootOf
      (physicalInterfaceCubeTranslateAction (-v)
        (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction v I.1)).1)).1 = I.1
    unfold physicalInterfaceRootOf
    have hcomm (k : ℤ) (J : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
        physicalInterfaceCubeTranslateAction (-v)
            (physicalInterfaceVerticalAction k J) =
          physicalInterfaceVerticalAction k
            (physicalInterfaceCubeTranslateAction (-v) J) := by
      apply Subtype.ext
      rw [physicalInterfaceCubeTranslateAction_val,
        physicalInterfaceVerticalAction_val, physicalInterfaceVerticalAction_val,
        physicalInterfaceCubeTranslateAction_val]
      funext c
      change J.1 ((c - (-v)) + (0, 0, -k)) =
        J.1 ((c + (0, 0, -k)) - (-v))
      apply congrArg J.1
      ext <;> simp [Prod.add_def, Prod.sub_def] <;> ring
    have hv : physicalInterfaceCubeTranslateAction (-v)
        (physicalInterfaceCubeTranslateAction v I.1) = I.1 := by
      rw [physicalInterfaceCubeTranslateAction_add]
      have hzero : -v + v = (0, 0, 0) := by ext <;> simp
      rw [hzero, physicalInterfaceCubeTranslateAction_zero]
    simp [physicalInterfaceRootOf, physicalInterfaceRootHeight_action,
      physicalInterfaceVerticalAction_comp, hcomm, hv, I.2]
  right_inv I := by
    apply Subtype.ext
    change (physicalInterfaceRootOf
      (physicalInterfaceCubeTranslateAction v
        (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction (-v) I.1)).1)).1 = I.1
    unfold physicalInterfaceRootOf
    have hcomm (k : ℤ) (J : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
        physicalInterfaceCubeTranslateAction v
            (physicalInterfaceVerticalAction k J) =
          physicalInterfaceVerticalAction k
            (physicalInterfaceCubeTranslateAction v J) := by
      apply Subtype.ext
      rw [physicalInterfaceCubeTranslateAction_val,
        physicalInterfaceVerticalAction_val, physicalInterfaceVerticalAction_val,
        physicalInterfaceCubeTranslateAction_val]
      funext c
      change J.1 ((c - v) + (0, 0, -k)) = J.1 ((c + (0, 0, -k)) - v)
      apply congrArg J.1
      ext <;> simp [Prod.add_def, Prod.sub_def] <;> ring
    have hv : physicalInterfaceCubeTranslateAction v
        (physicalInterfaceCubeTranslateAction (-v) I.1) = I.1 := by
      rw [physicalInterfaceCubeTranslateAction_add]
      have hzero : v + -v = (0, 0, 0) := by ext <;> simp
      rw [hzero, physicalInterfaceCubeTranslateAction_zero]
    simp [physicalInterfaceRootOf, physicalInterfaceRootHeight_action,
      physicalInterfaceVerticalAction_comp, hcomm, hv, I.2]

/-- The induced translate-then-reroot map is a bijection of the complete common-root carrier. -/
def physicalInterfaceCommonRootPhysicalTranslateEquiv {n Θ₁ Θ₂ : ℕ+}
    (v : TiltedIsing.Impl.Tetris.Cube) :
    PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
  (physicalInterface_commonRootHistoryEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm.trans
    ((physicalInterfaceRootPhysicalTranslateEquiv v).trans
      (physicalInterface_commonRootHistoryEquiv
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)))

/-- The root carrier is nonempty, hence its exponential-weighted partition is positive. -/
private theorem physicalInterfaceRootPartitionENN_pos {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    0 < physicalInterfaceRootPartitionENN U β hn φ hφ := by
  obtain ⟨σ, hσ, hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ 1
  let I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ := ⟨σ, ⟨1, hσ, hNB⟩⟩
  let R := physicalInterfaceRootOf I
  have hweight : 0 < interfacePerturbedWeight U β hn φ hφ R.1 := by
    unfold interfacePerturbedWeight
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  apply (lt_of_lt_of_le hweight ?_)
  unfold physicalInterfaceRootPartitionENN
  exact ENNReal.le_tsum (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
    interfacePerturbedWeight U β hn φ hφ J.1) R

/-- The diagonal-history partition is the sum of its complete matching-indexed fibers. -/
private theorem physicalInterfaceDiagonalHistoryPartitionENN_eq_imageWeights
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) :
    physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      U β hn =
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        interfaceImageWeight U β hn M.1 M.2 := by
  change (∑' P : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      PhysicalInterfaceMatchingHistoryFiber M,
      interfacePerturbedWeight U β hn P.1.1 P.1.2 P.2.2.1) = _
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro M
  exact physicalInterface_matchingHistoryFiberWeight_eq U β hn M

/-- The physical-interface sampling correspondence and stationarity node,
the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterface_samplingStationarity {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β →
      (physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤) ∧
      (physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        U β hn ≠ ⊤) ∧
      (physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ =
        ENNReal.ofReal (((n : ℕ) : ℝ)^2 /
          ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ))) ∧
      (∀ g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞,
        physicalInterfaceDiagonalHorizontalFaceExpectationENN U β hn φ hφ g /
            physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ =
          ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            physicalInterfaceRootProbability U β hn φ hφ I *
              g (physicalInterface_commonRootHistoryEquiv
                (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I)) ∧
      (∀ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootProbability U β hn φ hφ P =
          (ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
            ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1)) *
            physicalInterfaceCommonRootRelativeFiberWeight U β hn φ hφ P) /
            physicalInterfaceRootPartitionENN U β hn φ hφ) ∧
      (∀ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        ∀ v : TiltedIsing.Impl.Tetris.Cube,
          physicalInterfaceCommonRootProbability U β hn φ hφ
            (physicalInterfaceCommonRootPhysicalTranslate v P) =
          physicalInterfaceCommonRootProbability U β hn φ hφ P) := by
  obtain ⟨β₁, hfinite⟩ := physicalInterfaceLaw_rootedFiniteness U
  obtain ⟨β₂, hpartition⟩ := physicalInterface_partitionIdentity U
  let β₀ := max (max β₁ β₂) 1
  refine ⟨β₀, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ β hβ
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβ₂ : β₂ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβpositive : 0 < β := by
    have h : 1 ≤ β := le_trans (le_max_right _ _) hβ
    linarith
  have hfiniteNow := hfinite hn φ hφ β hβ₁
  have hpartitionNow := hpartition hn φ hφ β hβ₂
  let r : ℝ := ((n : ℕ) : ℝ)^2 /
    ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrootPos := physicalInterfaceRootPartitionENN_pos U β hn φ hφ
  have hdiagEq : physicalInterfaceDiagonalHistoryPartitionENN
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn =
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        interfaceImageWeight U β hn M.1 M.2 :=
    physicalInterfaceDiagonalHistoryPartitionENN_eq_imageWeights U β hn
  have hpartition' : physicalInterfaceRootPartitionENN U β hn φ hφ =
      ENNReal.ofReal r * physicalInterfaceDiagonalHistoryPartitionENN
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn := by
    calc
      _ = ENNReal.ofReal r *
          (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
            interfaceImageWeight U β hn M.1 M.2) := hpartitionNow
      _ = _ := by rw [← hdiagEq]
  have hdiagNeTop : physicalInterfaceDiagonalHistoryPartitionENN
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn ≠ ⊤ := by
    intro htop
    have hmul : ENNReal.ofReal r * physicalInterfaceDiagonalHistoryPartitionENN
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn = ⊤ := by
      rw [htop]
      exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hr))
    rw [← hpartition'] at hmul
    exact hfiniteNow hmul
  have hdiagPos : 0 < physicalInterfaceDiagonalHistoryPartitionENN
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn := by
    by_contra hnonpos
    have hzero : physicalInterfaceDiagonalHistoryPartitionENN
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn = 0 :=
      le_antisymm (not_lt.mp hnonpos) bot_le
    rw [hzero, mul_zero] at hpartition'
    exact (ne_of_gt hrootPos) hpartition'
  have hfaceMass : physicalInterfaceDiagonalHorizontalFaceMassENN U β hn φ hφ =
      physicalInterfaceRootPartitionENN U β hn φ hφ :=
    physicalInterfaceDiagonalHorizontalFaceMassENN_eq_rootPartition U β hn φ hφ
  have hfaceProb : physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ =
      ENNReal.ofReal r := by
    unfold physicalInterfaceDiagonalHorizontalFaceProbabilityENN
    rw [hfaceMass, hpartition']
    exact ENNReal.mul_div_cancel_right hdiagPos.ne' hdiagNeTop
  refine ⟨hfiniteNow, ?_⟩
  refine ⟨hdiagNeTop, ?_⟩
  refine ⟨hfaceProb, ?_⟩
  refine ⟨?_, ?_⟩
  · intro g
    rw [physicalInterfaceDiagonalHorizontalFaceExpectationENN, hfaceProb]
    let Z := physicalInterfaceRootPartitionENN U β hn φ hφ
    let D := physicalInterfaceDiagonalHistoryPartitionENN
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn
    have hmass : ENNReal.ofReal r = Z / D := by
      calc
        ENNReal.ofReal r = ENNReal.ofReal r * D / D :=
          (ENNReal.mul_div_cancel_right hdiagPos.ne' hdiagNeTop).symm
        _ = Z / D := by rw [← hpartition']
    have hZPos : Z ≠ 0 := (ne_of_gt hrootPos)
    have hZNeTop : Z ≠ ⊤ := hfiniteNow
    have hnum := physicalInterfaceDiagonalHorizontalFaceNumeratorENN_eq_commonRoot
      U β hn φ hφ g
    have hratioCancel :
        ((∑' X : PhysicalInterfaceDiagonalHorizontalFaceCarrier n Θ₁ Θ₂,
          physicalInterfaceDiagonalHistoryWeight U β hn X.1 *
            g ((physicalInterfaceDiagonalCommonRootSectionEquiv n Θ₁ Θ₂).symm X)) / D) /
            ENNReal.ofReal r =
          (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
            physicalInterfaceCommonRootWeight U β hn φ hφ P * g P) / Z := by
      rw [hnum]
      rw [hmass]
      conv_lhs => arg 1; rw [← ENNReal.div_mul_div_cancel hZPos hZNeTop]
      have hqPos : 0 < Z / D := by rw [← hmass]; exact ENNReal.ofReal_pos.mpr hr
      have hqNeTop : Z / D ≠ ⊤ := by rw [← hmass]; exact ENNReal.ofReal_ne_top
      exact ENNReal.mul_div_cancel_right hqPos.ne' hqNeTop
    have hcommon :
        (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
          physicalInterfaceCommonRootWeight U β hn φ hφ P * g P) / Z =
          ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
            physicalInterfaceCommonRootProbability U β hn φ hφ P * g P := by
      calc
        _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
            (physicalInterfaceCommonRootWeight U β hn φ hφ P * g P) / Z :=
          calc
            _ = (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
                physicalInterfaceCommonRootWeight U β hn φ hφ P * g P) * Z⁻¹ := by
                  rw [ENNReal.div_eq_inv_mul, mul_comm]
            _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
                (physicalInterfaceCommonRootWeight U β hn φ hφ P * g P) * Z⁻¹ :=
                  ENNReal.tsum_mul_right.symm
            _ = _ := by
                  apply tsum_congr
                  intro P
                  rw [ENNReal.div_eq_inv_mul, mul_comm]
        _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
            (physicalInterfaceCommonRootWeight U β hn φ hφ P / Z) * g P := by
          apply tsum_congr
          intro P
          exact ENNReal.mul_div_right_comm
        _ = _ := by simp [physicalInterfaceCommonRootProbability, Z]
    calc
      _ = (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
          physicalInterfaceCommonRootProbability U β hn φ hφ P * g P) := hratioCancel.trans hcommon
      _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          physicalInterfaceRootProbability U β hn φ hφ I *
            g (physicalInterface_commonRootHistoryEquiv
              (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I) :=
        (physicalInterfaceCommonRoot_probability_expectation U β hn φ hφ g).symm
  · refine ⟨?_, ?_⟩
    · intro P
      exact physicalInterfaceCommonRoot_probability_factorization U β hn φ hφ P
    · intro P v
      have hweight :
          physicalInterfaceCommonRootWeight U β hn φ hφ
            (physicalInterfaceCommonRootPhysicalTranslate v P) =
          physicalInterfaceCommonRootWeight U β hn φ hφ P := by
        let e := physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        let I := e.symm P
        change interfacePerturbedWeight U β hn φ hφ
          (e.symm (e (physicalInterfaceRootOf
            (physicalInterfaceCubeTranslateAction v I.1)))).1 =
          interfacePerturbedWeight U β hn φ hφ (e.symm P).1
        rw [Equiv.symm_apply_apply]
        calc
          interfacePerturbedWeight U β hn φ hφ
              (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction v I.1)).1 =
            interfacePerturbedWeight U β hn φ hφ
              (physicalInterfaceCubeTranslateAction v I.1) := by
                change interfacePerturbedWeight U β hn φ hφ
                  (physicalInterfaceVerticalAction _ _ ) = _
                exact physicalInterfacePerturbedWeight_vertical U β hn φ hφ
                  (physicalInterfaceCubeTranslateAction v I.1) _
          _ = interfacePerturbedWeight U β hn φ hφ I.1 :=
            physicalInterfacePerturbedWeight_cubeTranslate U β hn φ hφ I.1 v
      unfold physicalInterfaceCommonRootProbability
      rw [hweight]

/-! **Statement — `prop:physical-interface-law#sampling-stationarity`**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statement:

```lean
theorem physicalInterface_samplingStationarity {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β →
      (physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤) ∧
      (physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        U β hn ≠ ⊤) ∧
      (physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ =
        ENNReal.ofReal (((n : ℕ) : ℝ)^2 /
          ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ))) ∧
      (∀ g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞,
        physicalInterfaceDiagonalHorizontalFaceExpectationENN U β hn φ hφ g /
            physicalInterfaceDiagonalHorizontalFaceProbabilityENN U β hn φ hφ =
          ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            physicalInterfaceRootProbability U β hn φ hφ I *
              g (physicalInterface_commonRootHistoryEquiv
                (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I)) ∧
      (∀ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootProbability U β hn φ hφ P =
          (ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
            ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1)) *
            physicalInterfaceCommonRootRelativeFiberWeight U β hn φ hφ P) /
            physicalInterfaceRootPartitionENN U β hn φ hφ) ∧
      (∀ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        ∀ v : TiltedIsing.Impl.Tetris.Cube,
          physicalInterfaceCommonRootProbability U β hn φ hφ
            (physicalInterfaceCommonRootPhysicalTranslate v P) =
          physicalInterfaceCommonRootProbability U β hn φ hφ P)
```

* The perturbation is the sole input: `(U : InterfacePerturbation C₀)`.
* The large-temperature threshold is chosen before all torus and matching data: `∃ β₀, ∀ n Θ₁ Θ₂ ...`.
* The rooted and diagonal-history laws both have finite normalizers: the first two conjuncts.
* The actual perturbed diagonal-history law has horizontal-face probability `n²/N₀`: the third conjunct.
* Conditioning on that event gives the rooted physical-interface law pushed through the common-root equivalence: the `∀ g` clause.
* The common-rooted joint atom factors into its SOS atom and full interface-fiber contribution: the next `∀ P` clause.
* The joint law is stationary under physical translation followed by common rerooting: the final `∀ P ∀ v` clause.
* The diagonal carrier is matching-indexed with the complete interface history fiber, and its atom uses `interfacePerturbedWeight U β ...`.
-/

end
end TiltedIsing.Impl.Transfer
