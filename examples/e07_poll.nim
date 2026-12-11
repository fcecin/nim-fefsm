## Polling with a single visit-wide deadline: an internal transition keeps the
## visit, state effects, and timer alive while the activity runs repeatedly.
## Events carry a text payload inspected by guards and transition effects.

import fefsm, fefsm/fsm_driver

machine poll:
  initial Idle
  final {Found, Wrong, Lost}
  effects Note, Connect, Disconnect

  Idle -- Begin --> Asking
  # Internal transition (no target): keeps the visit and its timer alive.
  Asking -- NotYet / {Note}
  Asking -- Got[Wanted] / {Note} --> Found
  Asking -- Got / {Note} --> Wrong
  Asking -- TooLate --> Lost

  Asking.entry / {Connect}
  Asking.exit / {Disconnect}

  triggers Idle, {Begin}
  triggers Asking, {NotYet, Got, TooLate}

type
  Search = ref object
    want: string
    answers: seq[string]
    asked: int
    notes: seq[string]

  Reply = object ## Event carrying a trigger and the server's text reply.
    trigger: PollTrigger
    text: string

drive poll(s: Search, r: Reply):
  guard Wanted = r.text == s.want
  effect Note = s.notes.add($r.trigger & " \"" & r.text & "\"")
  effect Connect = s.notes.add("connect")
  effect Disconnect = s.notes.add("disconnect")

  activity Asking:
    inc s.asked
    await sleepAsync(3.milliseconds)
    if s.asked > s.answers.len or s.answers[s.asked - 1] == "":
      return Reply(trigger: NotYet)
    return Reply(trigger: Got, text: s.answers[s.asked - 1])

  # Single deadline covering all polls within one visit of Asking.
  after Asking, 100.milliseconds, TooLate

proc run(want: string, answers: seq[string]): Future[Search] {.async.} =
  let s = Search(want: want, answers: answers)
  let d = newPoll(s)
  d.start(Reply(trigger: Begin))
  await d.waitFinal()
  s.notes.add("ended in " & $d.state)
  s

when isMainModule:
  echo "-- matching third answer"
  for note in waitFor(run("gold", @["", "", "gold"])).notes:
    echo note
  echo "-- wrong second answer"
  for note in waitFor(run("gold", @["", "lead"])).notes:
    echo note
  echo "-- deadline expired"
  let silent = waitFor run("gold", @[])
  echo "activity ran multiple times: ", silent.asked > 1
  echo silent.notes[^1]
  echo "-- mermaid diagram"
  echo poll.toMermaid()
