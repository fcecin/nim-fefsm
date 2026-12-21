## The source location of a transition, and whether it keeps the full path.
##
## Invariants:
## * This module imports nothing, so `fsm_core` can import it.
## * A full path names a directory of the machine that built the program, and a
##   constant machine carries its origins into the binary. So a release or
##   danger build leaves the path out: it tells nobody the home directory of its
##   builder, and two checkouts give the same bytes.
## * `file` and `line` are always there, because findings and `$` show them.
## * `callSite` stands in a template of the library, and gives the place where the
##   code of the user calls that template.

const
  fefsmFullPaths {.booldefine.} = false
    ## `-d:fefsmFullPaths` keeps the paths in `-d:release` and `-d:danger` builds.

  recordsFullPaths* = fefsmFullPaths or not (defined(release) or defined(danger))
    ## Whether `add` fills in `FsmCodeOrigin.path`.

template callSite*(Origin: typedesc): untyped =
  ## The place of the call of the template that has this line, as an `Origin`.
  const
    info = instantiationInfo(-2)
    fullPath =
      when recordsFullPaths: instantiationInfo(-2, fullPaths = true).filename else: ""
  Origin(file: info.filename, line: info.line, path: fullPath, column: info.column + 1)
