import KonyGap.Proved
import KonyGap.Statement
import KonyObs.Proved
import KonyObs.Statement
example : @KonyObs.Proved.card_independent_tuples = @KonyObs.card_independent_tuples := rfl
example : @KonyObs.Proved.exists_sparse_progression = @KonyObs.exists_sparse_progression := rfl
example : @KonyObs.Proved.exists_short_subset_of_box = @KonyObs.exists_short_subset_of_box := rfl
#print axioms KonyObs.Proved.card_independent_tuples
#print axioms KonyObs.Proved.exists_sparse_progression
#print axioms KonyObs.Proved.exists_short_subset_of_box
example : @KonyGap.Proved.exists_thin_shifts = @KonyGap.exists_thin_shifts := rfl
example : @KonyGap.Proved.exists_largest_gap_obstruction = @KonyGap.exists_largest_gap_obstruction := rfl
example : @KonyGap.Proved.exists_uniform_sumset = @KonyGap.exists_uniform_sumset := rfl
example : @KonyGap.Proved.exists_majority_obstruction = @KonyGap.exists_majority_obstruction := rfl
example : @KonyGap.Proved.exists_subsets_below_half = @KonyGap.exists_subsets_below_half := rfl
#print axioms KonyGap.Proved.exists_thin_shifts
#print axioms KonyGap.Proved.exists_largest_gap_obstruction
#print axioms KonyGap.Proved.exists_uniform_sumset
#print axioms KonyGap.Proved.exists_majority_obstruction
#print axioms KonyGap.Proved.exists_subsets_below_half
