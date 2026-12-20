import AmplitudeNorm.CoherentReversiblePencilRecoveryCoordinates

/-! All original pair degrees survive actual input specialization. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery

 theorem rename_pair_degree {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ ℂ) (x y : σ) (d : ℕ)
    (h : ∀ a ∈ P.support, a x + a y = d) :
    ∀ a ∈ (rename f P).support, a (f x)+a (f y)=d := by
  classical
  intro a ha
  rw [support_rename_of_injective hf] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  simpa only [Finsupp.mapDomain_apply_of_injective hf] using h b hb

 theorem witnessCoordinates_free_not_mem_range (m : ℕ) (b : Bool) :
    baseVariable m (baseVariable (m+1) b) ∉ Set.range (witnessCoordinates m) := by
  rintro ⟨p,hp⟩
  change pencilCoordinates m (.inr p.1,p.2) = _ at hp
  rw [← pencilCoordinates_free m b] at hp
  have he := congrArg Prod.fst ((pencilCoordinates m).injective hp)
  cases he

 theorem renamed_witness_free_degree (m : ℕ)
    (W : MvPolynomial ((Fin (m+1) ⊕ Fin m) × Bool) ℂ) :
    ∀ a ∈ (rename (witnessCoordinates m) W).support,
      a (baseVariable m (baseVariable (m+1) false)) +
        a (baseVariable m (baseVariable (m+1) true)) = 0 := by
  classical
  intro a ha
  rw [support_rename_of_injective (witnessCoordinates_injective m)] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  rw [Finsupp.mapDomain_of_notMem_range _ _ (witnessCoordinates_free_not_mem_range m false),
    Finsupp.mapDomain_of_notMem_range _ _ (witnessCoordinates_free_not_mem_range m true)]
  rfl

 theorem specialized_witness_degrees (m : ℕ)
    (W : MvPolynomial ((Fin (m+1) ⊕ Fin m) × Bool) ℂ)
    (hW : ∀ a ∈ W.support, ∀ i, a (i,false)+a (i,true)=2)
    (E : Fin m → ℂ × ℂ) :
    BoundaryHomogeneous (m+1) (specializeBoundaries m (rename (witnessCoordinates m) W) E)
      (fun _ => 2) ∧
    (∀ a ∈ (specializeBoundaries m (rename (witnessCoordinates m) W) E).support,
      a (baseVariable (m+1) false)+a (baseVariable (m+1) true)=0) := by
  have hh := boundaryHomogeneous_rename m _ (witnessCoordinates_injective m)
    (fun i b => (.inr i,b)) (fun _ _ => rfl) W (fun _ => 2)
    (fun a ha i => hW a ha (.inr i))
  constructor
  · intro a ha i
    apply specializeBoundaries_preserves_pair_degree m _ _ hh
      (boundaryVariable (m+1) i false) (boundaryVariable (m+1) i true) 2 _ E a ha
    simpa only [witnessCoordinates_output] using rename_pair_degree (witnessCoordinates m)
      (witnessCoordinates_injective m) W (.inl i,false) (.inl i,true) 2
      (fun a ha => hW a ha (.inl i))
  · exact specializeBoundaries_preserves_pair_degree m _ _ hh _ _ 0
      (renamed_witness_free_degree m W) E

 theorem specialized_determinant_degrees (m : ℕ)
    (D : MvPolynomial ((Unit ⊕ (Fin (m+1) ⊕ Fin m)) × Bool) ℂ)
    (hD : ∀ a ∈ D.support, ∀ i, a (i,false)+a (i,true)=2)
    (E : Fin m → ℂ × ℂ) :
    BoundaryHomogeneous (m+1) (specializeBoundaries m (rename (pencilCoordinates m) D) E)
      (fun _ => 2) ∧
    (∀ a ∈ (specializeBoundaries m (rename (pencilCoordinates m) D) E).support,
      a (baseVariable (m+1) false)+a (baseVariable (m+1) true)=2) := by
  have hh := boundaryHomogeneous_rename m _ (pencilCoordinates m).injective
    (fun i b => (.inr (.inr i),b)) (fun _ _ => rfl) D (fun _ => 2)
    (fun a ha i => hD a ha (.inr (.inr i)))
  constructor
  · intro a ha i
    apply specializeBoundaries_preserves_pair_degree m _ _ hh
      (boundaryVariable (m+1) i false) (boundaryVariable (m+1) i true) 2 _ E a ha
    exact rename_pair_degree (pencilCoordinates m)
      (pencilCoordinates m).injective D (.inr (.inl i),false) (.inr (.inl i),true) 2
      (fun a ha => hD a ha (.inr (.inl i)))
  · apply specializeBoundaries_preserves_pair_degree m _ _ hh _ _ 2 _ E
    exact rename_pair_degree (pencilCoordinates m)
      (pencilCoordinates m).injective D (.inl (),false) (.inl (),true) 2
      (fun a ha => hD a ha (.inl ()))

end AmplitudeNorm.CoherentReversiblePencilRecovery
