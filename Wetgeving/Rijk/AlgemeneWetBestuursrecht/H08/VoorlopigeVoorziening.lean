import Basis.Verwijzing
import Basis.Tijd

/-!
# Awb titel 8.3: voorlopige voorziening

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:81–8:84, en van art. 8:41
wat art. 8:82 van toepassing verklaart (lid 2 en 5).

Andere wetten wijken op drie punten af: het griffierecht, het horen en de uitspraak. Die drie staan samen
in `Voorzieningregime`. Art. 6 Wet tijdelijk huisverbod en art. 154a lid 10 Gemeentewet geven een eigen
regime.
-/

namespace Wetgeving.Awb

/-! ## Art. 8:81: het verzoek -/

/-- Art. 8:81 lid 1: de procedure over de hoofdzaak. -/
@[artikel "8:81" 1]
inductive Hoofdzaak where
  /-- Beroep bij de bestuursrechter. -/
  | beroep
  /-- Bezwaar, voorafgaand aan een mogelijk beroep bij de bestuursrechter. -/
  | bezwaar
  /-- Administratief beroep, voorafgaand aan een mogelijk beroep bij de bestuursrechter. -/
  | administratiefBeroep
  deriving DecidableEq, Repr

/-- De hoedanigheid van de verzoeker (art. 8:81 lid 2 en 3). -/
@[artikel "8:81"]
inductive Verzoeker where
  /-- Partij in de hoofdzaak bij de bestuursrechter. -/
  | partij
  /-- Indiener van het bezwaarschrift of van het administratief beroepschrift. -/
  | indiener
  /-- Belanghebbende die geen recht heeft tot het instellen van administratief beroep. -/
  | belanghebbendeZonderAdministratiefBeroep
  | ander
  deriving DecidableEq, Repr

/-- Art. 8:81 lid 2 en 3: wie het verzoek kan doen. -/
@[artikel "8:81"]
def art8_81_magVerzoeken : Hoofdzaak → Verzoeker → Bool
  | .beroep, .partij => true
  | .bezwaar, .indiener => true
  | .administratiefBeroep, .indiener => true
  | .administratiefBeroep, .belanghebbendeZonderAdministratiefBeroep => true
  | _, _ => false

/-- Art. 8:81 lid 1–3: de voorzieningenrechter kan een voorziening treffen. Er loopt een hoofdzaak
(`none`: geen), de verzoeker mag het verzoek doen en onverwijlde spoed vereist het, gelet op de betrokken
belangen (open norm). -/
@[artikel "8:81"]
def art8_81_kanTreffen (h : Option Hoofdzaak) (v : Verzoeker) (onverwijldeSpoed : Bool) : Bool :=
  h.any (art8_81_magVerzoeken · v) && onverwijldeSpoed

/-- Art. 8:81 lid 5: is vóór de zitting op het bezwaar of administratief beroep beslist en stelt de
verzoeker beroep in, dan geldt het verzoek als gedaan hangende dat beroep. -/
@[artikel "8:81" 5]
def art8_81_lid5_hoofdzaak (h : Hoofdzaak) (beslistVoorZitting beroepIngesteld : Bool) :
    Option Hoofdzaak :=
  if h != .beroep && beslistVoorZitting then (if beroepIngesteld then some .beroep else none)
  else some h

/-- Zonder bezwaar of beroep geen voorlopige voorziening. -/
theorem art8_81_connexiteit (v : Verzoeker) (s : Bool) : art8_81_kanTreffen none v s = false := rfl

/-! ## Art. 8:82: griffierecht -/

/-- Art. 8:41 lid 2: waarvan het griffierecht afhangt. -/
@[artikel "8:41" 2]
inductive Griffierechtgroep where
  /-- a: natuurlijke persoon, besluit uit de Regeling verlaagd griffierecht. -/
  | natuurlijkVerlaagd
  /-- b: natuurlijke persoon, ander besluit. -/
  | natuurlijk
  /-- c: anders dan door een natuurlijke persoon. -/
  | rechtspersoon
  deriving DecidableEq, Repr

/-- Art. 8:41 lid 2: het griffierecht voor de hoofdzaak, in euro. -/
@[artikel "8:41" 1, artikel "8:41" 2]
def art8_41_lid2_griffierecht : Griffierechtgroep → Nat
  | .natuurlijkVerlaagd => 51
  | .natuurlijk => 187
  | .rechtspersoon => 371

/-- Art. 8:41 lid 5: de betaaltermijn in de hoofdzaak. -/
@[artikel "8:41" 5]
def art8_41_lid5_betaaltermijn : Nat := weken 4

/-- Art. 8:82 lid 2: voor het verzoek is evenveel verschuldigd als voor de hoofdzaak. -/
@[artikel "8:82" 2]
def art8_82_lid2_griffierecht (g : Griffierechtgroep) : Nat := art8_41_lid2_griffierecht g

/-- Art. 8:82 lid 3: twee weken om te betalen; de voorzieningenrechter kan de termijn korter stellen. -/
@[artikel "8:82" 3]
def art8_82_lid3_betaaltermijn (gesteld : Option Nat) : Nat :=
  min (weken 2) (gesteld.getD (weken 2))

/-- Art. 8:82 lid 4: waarom het verzoek is ingetrokken. -/
@[artikel "8:82" 4]
inductive Intrekkingsreden where
  /-- a: het bestuursorgaan schort de uitvoering tijdens de hoofdzaak op. -/
  | uitvoeringOpgeschort
  /-- b: de geadresseerde neemt de gevraagde voorlopige maatregelen. -/
  | maatregelenToegezegd
  | anders
  deriving DecidableEq, Repr

/-- Art. 8:82 lid 4: de griffier betaalt het griffierecht terug als dit schriftelijk aan de rechter is
gemeld. -/
@[artikel "8:82" 4]
def art8_82_lid4_terugbetalen (r : Intrekkingsreden) (schriftelijkGemeld : Bool) : Bool :=
  r != .anders && schriftelijkGemeld

/-! ## Art. 8:83 en 8:84: behandeling en uitspraak -/

/-- Wanneer de verzoeker wordt gehoord. -/
@[artikel "8:83" 1]
inductive Hoormoment where
  /-- Art. 8:83 lid 1: partijen worden zo spoedig mogelijk voor een zitting uitgenodigd. -/
  | zittingZoSpoedigMogelijk
  /-- Afwijking: binnen zoveel dagen (art. 6 lid 1 onder a Wet tijdelijk huisverbod). -/
  | binnenDagen (n : Nat)
  /-- Afwijking: zo mogelijk nog tijdens de ophouding (art. 154a lid 10 onder a Gemeentewet). -/
  | zoMogelijkTijdensOphouding
  deriving DecidableEq, Repr

/-- Wanneer de voorzieningenrechter uitspraak doet. -/
@[artikel "8:84" 1]
inductive Uitspraakmoment where
  /-- Art. 8:84 lid 1. -/
  | zoSpoedigMogelijk
  /-- Afwijking: onmiddellijk na het horen; `urenBijBijzondereOmstandigheden`: het uitstel dat dan
  mogelijk is. -/
  | onmiddellijkNaHoren (urenBijBijzondereOmstandigheden : Option Nat)
  deriving DecidableEq, Repr

/-- De regels waarvan andere wetten afwijken. -/
@[artikel "8:82" 1, artikel "8:83" 1, artikel "8:84" 1]
structure Voorzieningregime where
  /-- Art. 8:82 lid 1: de griffier heft griffierecht. -/
  griffierecht : Bool := true
  horen : Hoormoment := .zittingZoSpoedigMogelijk
  uitspraak : Uitspraakmoment := .zoSpoedigMogelijk
  deriving DecidableEq, Repr

/-- Art. 8:82 lid 1, 8:83 lid 1 en 8:84 lid 1: het gewone regime. -/
@[artikel "8:82" 1, artikel "8:83" 1, artikel "8:84" 1]
def gewoonRegime : Voorzieningregime := {}

/-- Het griffierecht dat bij dit regime verschuldigd is. -/
@[artikel "8:82"]
def Voorzieningregime.verschuldigd (r : Voorzieningregime) (g : Griffierechtgroep) : Nat :=
  if r.griffierecht then art8_82_lid2_griffierecht g else 0

/-- De uitspraak komt op tijd: `urenNaHoren` uur na het horen (0: onmiddellijk). "Zo spoedig mogelijk"
heeft geen vaste termijn en is dus een oordeel. -/
@[artikel "8:84" 1]
def Uitspraakmoment.opTijd (u : Uitspraakmoment) (urenNaHoren : Nat)
    (bijzondereOmstandigheden zoSpoedigMogelijk : Bool) : Bool :=
  match u with
  | .zoSpoedigMogelijk => zoSpoedigMogelijk
  | .onmiddellijkNaHoren uitstel =>
      urenNaHoren == 0 || (bijzondereOmstandigheden && uitstel.any fun n => decide (urenNaHoren ≤ n))

/-- Art. 8:83 lid 1 met 8:58: nadere stukken kunnen tot één dag voor de zitting worden ingediend. -/
@[artikel "8:83" 1]
def art8_83_lid1_stukkenOpTijd (ingediend zitting : Dag) : Bool := decide (ingediend + 1 ≤ zitting)

/-- Art. 8:83 lid 3 en 4: uitspraak zonder zitting. `kennelijk`: kennelijk onbevoegd, niet-ontvankelijk,
ongegrond of gegrond. Anders alleen als onverwijlde spoed het vereist en partijen niet in hun belangen
worden geschaad. -/
@[artikel "8:83"]
def art8_83_zonderZitting (kennelijk spoedVereistHet partijenGeschaad : Bool) : Bool :=
  kennelijk || (spoedVereistHet && !partijenGeschaad)

/-- Art. 8:84 lid 2: waartoe de uitspraak strekt. -/
@[artikel "8:84" 2]
inductive Voorzieninguitspraak where
  | onbevoegd                    -- a
  | nietOntvankelijk             -- b
  | afwijzing                    -- c
  | toewijzing (geheel : Bool)   -- d
  deriving DecidableEq, Repr

/-- Art. 8:84 lid 3: alleen aan een toewijzing kan de voorwaarde van financiële zekerheid worden
verbonden. -/
@[artikel "8:84" 3]
def art8_84_lid3_zekerheidMogelijk : Voorzieninguitspraak → Bool
  | .toewijzing _ => true
  | _ => false

/-- In het gewone regime betaalt een natuurlijke persoon € 187, in twee weken in plaats van vier. -/
example : gewoonRegime.verschuldigd .natuurlijk = 187 ∧
    art8_82_lid3_betaaltermijn none = 14 ∧ art8_41_lid5_betaaltermijn = 28 := by decide

end Wetgeving.Awb
