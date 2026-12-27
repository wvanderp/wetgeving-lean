import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Goedkeuring
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Vernietiging
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bestuur

/-!
# Wet op de rechterlijke organisatie: toezicht op stukken en beslissingen (art. 21a, 26 lid 2–3, 32, 34, 35 lid 4, 37 en 106)

Bron: BWBR0001830, toestand van 1 juli 2025.
<https://wetten.overheid.nl/BWBR0001830/2025-07-01>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-! ## Instemming vooraf door de Raad voor de rechtspraak -/

/-- Wat van een gerecht de instemming van de Raad behoeft. -/
@[artikel "21a" 1, artikel "23a" 2, artikel "26" 2, artikel "32" 2, artikel "34" 1, artikel "35" 4]
inductive Instemmingsstuk where
  /-- Art. 21a en 23a lid 2: de reglementen, ook het gemeenschappelijke. -/
  | reglement (r : Reglement)
  /-- Art. 26: de klachtregeling. -/
  | klachtregeling
  /-- Art. 32: de begroting. -/
  | begroting
  /-- Art. 34: een uitgave zolang er geen begroting met instemming is. -/
  | uitgave
  /-- Art. 35: de jaarrekening. -/
  | jaarrekening
  deriving DecidableEq, Repr

/-- Waarom de Raad instemming wil weigeren. -/
@[artikel "21a" 2, artikel "26" 3, artikel "32" 3, artikel "34" 2, artikel "35" 4]
inductive Instemmingsbezwaar where
  | strijdMetRecht
  /-- Het belang van een goede bedrijfsvoering van het gerecht. -/
  | bedrijfsvoering
  /-- Het algemeen belang, zoals een goede toegankelijkheid van rechtspraak. -/
  | algemeenBelang
  deriving DecidableEq, Repr

/-- **Op welke gronden mag de Raad weigeren?** Bij reglementen het ruimst ("het algemeen belang, daaronder begrepen [...] een goede bedrijfsvoering"),
bij de jaarrekening alleen wegens strijd met het recht. -/
@[artikel "21a" 2, artikel "23a" 2, artikel "26" 3, artikel "32" 3, artikel "34" 2, artikel "35" 4]
def Instemmingsstuk.magWeigeren : Instemmingsstuk → Instemmingsbezwaar → Bool
  | _, .strijdMetRecht => true
  | .jaarrekening, _ => false
  | _, .bedrijfsvoering => true
  | .reglement _, .algemeenBelang => true
  | _, .algemeenBelang => false

/-- **De Raad kan een slechte toegankelijkheid tegenhouden in het zaaksverdelingsreglement, niet in de begroting.** -/
theorem toegankelijkheid_begroting (r : Reglement) : (Instemmingsstuk.reglement r).magWeigeren .algemeenBelang = true ∧
    Instemmingsstuk.begroting.magWeigeren .algemeenBelang = false := ⟨rfl, rfl⟩

/-- Een weigering is ook een onthouding van goedkeuring in de zin van art. 10:28 Awb: een rechtsgrond die strijdt met een rechterlijke uitspraak telt niet. -/
@[artikel "21a" 1, artikel "26" 2, artikel "32" 2, artikel "34" 2, artikel "35" 4]
def Instemmingsstuk.weigeringToegestaan (s : Instemmingsstuk) (b : Instemmingsbezwaar) (uitspraak strijdigMetUitspraak : Bool) : Bool :=
  s.magWeigeren b && Awb.Onthouding.toegestaan
    { strijdMetRecht := b == .strijdMetRecht, wettelijkeGrond := b != .strijdMetRecht, rechterlijkeUitspraak := uitspraak,
      strijdigMetUitspraak := strijdigMetUitspraak }

/-- Hoe lang de Raad heeft. -/
@[artikel "21a" 1, artikel "23a" 2, artikel "26" 2, artikel "32" 4, artikel "34" 3, artikel "35" 4]
inductive Instemmingstermijn where
  /-- Art. 10:31 Awb: dertien weken na verzending, met één verdaging. -/
  | awb
  /-- Art. 32 lid 4 en 34 lid 3: acht weken na ontvangst, zonder verdaging. -/
  | achtWeken
  deriving DecidableEq, Repr

/-- Alleen voor de begroting en uitgaven geldt een eigen, kortere termijn; daar is art. 10:31 Awb niet van toepassing verklaard. -/
@[artikel "21a" 1, artikel "23a" 2, artikel "26" 2, artikel "32" 2, artikel "32" 4, artikel "34" 2, artikel "34" 3, artikel "35" 4]
def Instemmingsstuk.termijn : Instemmingsstuk → Instemmingstermijn
  | .begroting | .uitgave => .achtWeken
  | _ => .awb

/-- De laatste dag waarop de Raad kan beslissen. `verzonden` en `ontvangen`: het verzoek. Op de acht weken is de Algemene termijnenwet toegepast. -/
@[artikel "32" 4, artikel "34" 3]
def Instemmingsstuk.uiterlijk (s : Instemmingsstuk) (verzonden ontvangen : Dag) (v : Awb.Goedkeuringsverdaging := .geen) : Option Dag :=
  match s.termijn with
  | .awb => Awb.art10_31_uiterlijk verzonden v
  | .achtWeken => AlgemeneTermijnenwet.einddag ontvangen (.weken 8)

/-- **Zwijgen is instemmen**, bij elk stuk: bij de begroting en uitgaven volgens deze wet, bij de rest volgens art. 10:31 lid 4 Awb. `beslisDag`: de dag
waarop de beslissing van de Raad er is. -/
@[artikel "32" 4, artikel "34" 3, artikel "21a" 1, artikel "26" 2, artikel "35" 4]
def Instemmingsstuk.instemmingVanRechtswege (s : Instemmingsstuk) (verzonden ontvangen dag : Dag) (v : Awb.Goedkeuringsverdaging)
    (beslisDag : Option Dag) : Bool :=
  Awb.art10_31_lid4_vanRechtswege false && (s.uiterlijk verzonden ontvangen v).any fun u => decide (u < dag) && beslisDag.all fun b => decide (u < b)

/-- Een begroting die op 1 oktober 2024 binnenkomt, heeft instemming als de Raad op 26 november 2024 nog niet heeft beslist; een reglement pas na 31 december. -/
example : Instemmingsstuk.begroting.uiterlijk (Datum.nr ⟨2024, 10, 1⟩) (Datum.nr ⟨2024, 10, 1⟩) = some (Datum.nr ⟨2024, 11, 26⟩) ∧
    (Instemmingsstuk.reglement .bestuurs).uiterlijk (Datum.nr ⟨2024, 10, 1⟩) (Datum.nr ⟨2024, 10, 1⟩) = some (Datum.nr ⟨2024, 12, 31⟩) := by
  decide +kernel

/-- Welke beslissing de Raad mag nemen: art. 10:29 en 10:30 Awb gelden bij elk stuk. Alleen bij uitgaven kan hij voorschriften stellen. -/
@[artikel "34" 4]
def Instemmingsstuk.voorschriftenMogelijk (s : Instemmingsstuk) : Bool := s == .uitgave

/-- Is een beslissing over instemming goed genomen? `Awb.Goedkeuringsbesluit` kent geen voorwaardelijke goedkeuring; art. 34 lid 4 maakt daarop een uitzondering. -/
@[artikel "21a" 1, artikel "26" 2, artikel "32" 2, artikel "34" 2, artikel "34" 4, artikel "35" 4]
def Instemmingsstuk.beslissingMogelijk (s : Instemmingsstuk) (b : Awb.Goedkeuringsbesluit) (overlegGeboden motiveringNoemtOverleg voorschriften : Bool) :
    Bool :=
  (!voorschriften || s.voorschriftenMogelijk) && b.toegestaan overlegGeboden motiveringNoemtOverleg

/-- **Zonder overleg vooraf kan de Raad niets weigeren.** -/
theorem weigering_naOverleg (s : Instemmingsstuk) (v : Bool) : s.beslissingMogelijk .onthouden false true v = false := by
  simp [Instemmingsstuk.beslissingMogelijk, Awb.Goedkeuringsbesluit.toegestaan]

/-! ## Uitgaven zonder begroting (art. 32 lid 5 en 34) -/

/-- Een uitgave van een gerecht. -/
@[artikel "32" 5, artikel "34" 1, artikel "34" 5]
structure Gerechtsuitgave where
  begrotingHeeftInstemming : Bool
  /-- Art. 32 lid 5: dringende spoed. -/
  dringendeSpoed : Bool := false
  instemmingVoorDezeUitgave : Bool := false
  /-- Art. 34 lid 5: de Raad heeft deze post tot dit bedrag vrijgegeven. -/
  vrijgegevenPost : Bool := false
  deriving DecidableEq, Repr

/-- Mag het bestuur de uitgave doen? -/
@[artikel "32" 5, artikel "34" 1, artikel "34" 5]
def Gerechtsuitgave.toegestaan (u : Gerechtsuitgave) : Bool :=
  u.begrotingHeeftInstemming || u.dringendeSpoed || u.instemmingVoorDezeUitgave || u.vrijgegevenPost

/-- Art. 32 lid 5: van een spoeduitgave hoort de Raad direct. -/
@[artikel "32" 5]
def Gerechtsuitgave.meldenAanRaad (u : Gerechtsuitgave) : Bool := !u.begrotingHeeftInstemming && u.dringendeSpoed

/-! ## Vernietiging achteraf (art. 37 en 106) -/

/-- Welke beslissing wordt vernietigd, en door wie. -/
@[artikel "37", artikel "106" 1]
inductive Vernietigbaar where
  /-- Art. 37: een beslissing van een gerechtsbestuur over art. 23 lid 1, door de Raad. -/
  | gerechtsbestuur
  /-- Art. 106 lid 1: een beslissing van de Raad over zijn taken van art. 91, bij koninklijk besluit. -/
  | raad
  /-- Art. 106 lid 1: een beslissing van de Raad over instemming met een reglement (art. 21a), bij koninklijk besluit. -/
  | raadOverReglement
  deriving DecidableEq, Repr

/-- De gronden; `kennelijk`: de strijd springt in het oog. Alleen bij het gerechtsbestuur moet dat. -/
@[artikel "37", artikel "106" 1]
def Vernietigbaar.grond (v : Vernietigbaar) (b : Instemmingsbezwaar) (kennelijk : Bool) : Bool :=
  match v, b with
  | .gerechtsbestuur, .algemeenBelang => false
  | .gerechtsbestuur, _ => kennelijk
  | .raad, .algemeenBelang => false
  | .raadOverReglement, _ => true
  | .raad, _ => true

/-- Art. 37 en 106 lid 2: ook de grenzen van art. 10:36–10:45 Awb gelden, zoals de dertien weken voor een privaatrechtelijk besluit. -/
@[artikel "37", artikel "106" 2]
def Vernietigbaar.kan (v : Vernietigbaar) (b : Instemmingsbezwaar) (kennelijk : Bool) (t : Awb.TeVernietigen) (dag : Dag) : Bool :=
  v.grond b kennelijk && t.kan (if b == .strijdMetRecht then .recht false else .algemeenBelang) dag

/-- **De Raad wordt strenger gecontroleerd dan een gerecht.** De Kroon mag een beslissing van de Raad ook vernietigen als de fout niet kennelijk is. -/
theorem raad_strenger : Vernietigbaar.gerechtsbestuur.grond .strijdMetRecht false = false ∧ Vernietigbaar.raad.grond .strijdMetRecht false = true :=
  ⟨rfl, rfl⟩

/-- Een beslissing over de juridische kwaliteit (art. 23 lid 3) valt buiten art. 37: dat noemt alleen de taken van art. 23 lid 1. -/
@[artikel "37"]
def art37_vatbaar (t : Bestuurstaak) : Bool := t != .juridischeKwaliteit

/-- Kan een gerecht bij de bestuursrechter terecht tegen een vernietiging of schorsing? Art. 106 lid 2 verklaart daarvoor "8:4, onderdeel a" Awb van overeenkomstige
toepassing. Dat gaat sinds de vernummering over de weigering van een elektronisch bericht; de uitsluiting voor vernietiging staat nu in art. 8:4 lid 1 onder d. -/
@[artikel "106" 2]
def art106_uitsluitingInWet : Awb.Beroepsuitsluiting := .weigeringElektronisch

/-- De bedoelde uitsluiting. -/
@[artikel "106" 2]
def art106_uitsluitingBedoeld : Awb.Beroepsuitsluiting := .schorsingOfVernietiging

/-- **De verwijzing is verouderd, maar de uitkomst blijft gelijk**: ook zonder art. 106 sluit de Awb zelf beroep tegen een vernietigingsbesluit uit. -/
@[verkeerdeVerwijzing in "106" lid 2, staat AlgemeneWetBestuursrecht "8:4" onder "a", bedoeld AlgemeneWetBestuursrecht "8:4" lid 1 onder "d"]
theorem art106_verwijzing : art106_uitsluitingInWet ≠ art106_uitsluitingBedoeld ∧ art106_uitsluitingBedoeld.geenBeroep = true := by decide

/-- Art. 93 lid 6: "artikel 8:2, onderdelen a en b" Awb, over een aanwijzing van de minister aan de Raad. Zo'n uitsluiting voor algemeen verbindende voorschriften en
beleidsregels staat nu in art. 8:3 lid 1 onder a en b; art. 8:2 heeft die onderdelen nog wel, maar gaat over ambtenaren en hun nabestaanden. -/
@[artikel "93" 6]
def art93_lid6_geenBeroep : Bool :=
  Awb.Beroepsuitsluiting.voorschrift.geenBeroep && Awb.Beroepsuitsluiting.beleidsregel.geenBeroep

end Wetgeving.WetOpDeRechterlijkeOrganisatie
