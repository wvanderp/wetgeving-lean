import Basis.Verwijzing
import Basis.Kalender

/-!
# Vreemdelingenwet 2000: het overgangsrecht van het Asiel- en migratiepact (12 juni 2026)

Bron: Stb. 2026, 127 (Uitvoerings- en implementatiewet Asiel- en migratiepact 2026), art. IX.
<https://zoek.officielebekendmakingen.nl/stb-2026-127.html>

De hoofdregel is onmiddellijke werking. Art. IX maakt uitzonderingen, en de belangrijkste gaat over asielaanvragen van vóór 12 juni 2026: voor
acht onderwerpen blijft daarop het oude recht van toepassing (lid 6). De beslistermijn is er daar een van.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De dag waarop het nieuwe asielrecht ging gelden. -/
def pactdatum : Datum := ⟨2026, 6, 12⟩

/-- Stb. 2026, 127, art. IX lid 6 onder a–h: de onderwerpen waarvoor een oude aanvraag het oude recht houdt. -/
inductive Asielonderwerp where
  /-- a: rechtmatig verblijf tijdens de procedure. -/
  | verblijfTijdensProcedure
  /-- b: afdoeningsgronden. -/
  | afdoeningsgronden
  /-- c: beslistermijnen. -/
  | beslistermijnen
  /-- d: rechtsgevolgen van de afwijzing. -/
  | gevolgenAfwijzing
  /-- e: beroepstermijnen. -/
  | beroepstermijnen
  /-- f: schorsende werking van het beroep. -/
  | schorsendeWerking
  /-- g: toetsingswijze in beroep. -/
  | toetsingInBeroep
  /-- h: termijnen waarbinnen uitspraak wordt gedaan. -/
  | uitspraaktermijnen
  /-- Al het andere, zoals de voornemenprocedure (lid 1) of de ingangsdatum van de vergunning. -/
  | ander
  deriving DecidableEq, Repr

/-- Stb. 2026, 127, art. IX lid 6: "Op aanvragen (…) ingediend voor 12 juni 2026, blijven de voorschriften (…) van toepassing, voor wat
betreft" de onderwerpen a–h. Bij intrekking van bescherming telt de dag waarop het onderzoek begon (lid 7). -/
def stb2026_127_artIX_lid6_oudRecht (o : Asielonderwerp) (ingediend : Dag) : Bool :=
  o != .ander && decide (ingediend < pactdatum.nr)

/-- Lid 6 onder c: op een oude aanvraag blijven art. 42 en 43 (oud) van toepassing. -/
def stb2026_127_artIX_lid6_oudeBeslistermijn (ingediend : Dag) : Bool := stb2026_127_artIX_lid6_oudRecht .beslistermijnen ingediend

/-- Stb. 2026, 127, art. IX lid 1: de oude voornemenprocedure blijft alleen gelden voor lopende aanvragen "waarin reeds een
voornemen is uitgebracht". -/
def stb2026_127_artIX_lid1_oudeVoornemenprocedure (voornemenVoor12juni2026 : Bool) : Bool := voornemenVoor12juni2026

/-- **De voornemenprocedure loopt anders over dan de rest**: zij staat niet in lid 6. Een oude aanvraag zonder voornemen houdt dus wel de oude
beslistermijn, maar krijgt geen voornemen meer. -/
theorem stb2026_127_voornemenApart (ingediend : Dag) (h : ingediend < pactdatum.nr) :
    stb2026_127_artIX_lid6_oudeBeslistermijn ingediend = true ∧ stb2026_127_artIX_lid6_oudRecht .ander ingediend = false ∧
    stb2026_127_artIX_lid1_oudeVoornemenprocedure false = false := by
  simp [stb2026_127_artIX_lid6_oudeBeslistermijn, stb2026_127_artIX_lid6_oudRecht, stb2026_127_artIX_lid1_oudeVoornemenprocedure, h]

end Wetgeving.Vreemdelingenwet2000
