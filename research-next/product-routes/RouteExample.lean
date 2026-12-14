import RouteLaunch
namespace Routes
open SumProduct Component

/-- A concrete seven-edge certificate. Search is outside the trust boundary. -/
theorem sample_steps :
    Good 144 16 392 16 ∧
    Good 144 16 408 24 ∧
    Good 144 16 432 32 ∧
    Good 144 16 464 48 ∧
    Good 144 16 512 80 ∧
    Good 144 16 592 160 ∧
    Good 144 16 752 368 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide, ⟨176*216,trivial,
      ⟨176,216,by decide,by decide,rfl,rfl⟩,⟨144,264,by decide,by decide,rfl,rfl⟩⟩,by decide⟩
  · exact ⟨by decide, ⟨192*216,trivial,
      ⟨192,216,by decide,by decide,rfl,rfl⟩,⟨144,288,by decide,by decide,rfl,rfl⟩⟩,by decide⟩
  · exact ⟨by decide, ⟨192*240,trivial,
      ⟨192,240,by decide,by decide,rfl,rfl⟩,⟨144,320,by decide,by decide,rfl,rfl⟩⟩,by decide⟩
  · exact ⟨by decide, ⟨219*245,trivial,
      ⟨219,245,by decide,by decide,rfl,rfl⟩,⟨147,365,by decide,by decide,rfl,rfl⟩⟩,by decide⟩
  · exact ⟨by decide, ⟨224*288,trivial,
      ⟨224,288,by decide,by decide,rfl,rfl⟩,⟨144,448,by decide,by decide,rfl,rfl⟩⟩,by decide⟩
  · exact ⟨by decide, ⟨288*304,trivial,
      ⟨288,304,by decide,by decide,rfl,rfl⟩,⟨144,608,by decide,by decide,rfl,rfl⟩⟩,by decide⟩
  · exact ⟨by decide, ⟨375*377,trivial,
      ⟨375,377,by decide,by decide,rfl,rfl⟩,⟨145,975,by decide,by decide,rfl,rfl⟩⟩,by decide⟩

theorem sample_launch : Launch 16 144 76 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := sample_steps
  refine ⟨1,98,2,by decide,by decide,by decide,by decide,by decide,e₁,?_⟩
  refine Run.next 102 3 (by decide) e₂ ?_
  refine Run.next 108 4 (by decide) e₃ ?_
  refine Run.next 116 6 (by decide) e₄ ?_
  refine Run.next 128 10 (by decide) e₅ ?_
  refine Run.next 148 20 (by decide) e₆ ?_
  refine Run.next 188 46 (by decide) e₇ ?_
  exact Run.done 280 (by decide)

end Routes

#print axioms Routes.sample_steps
#print axioms Routes.sample_launch
