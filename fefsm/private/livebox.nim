## Internal heap cell sharing a driver's live context with `drive` hooks
## without forming a reference cycle back to `FsmDriver` or using raw pointers.

type
  FsmLiveBox*[C] = ref object
    value*: C
