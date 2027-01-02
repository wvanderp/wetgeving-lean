import Basis.Verwijzing

/-!
# Algemene verordening gegevensbescherming, art. 2, 4 en 7: wanneer zij geldt, voor wie, en wat toestemming is

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>
-/

namespace Wetgeving.AVG

/-! ## Wanneer de verordening geldt (art. 2) -/

/-- De verwerkingen waarop de verordening niet van toepassing is (art. 2 lid 2). -/
@[artikel "2" 2]
inductive Buitengebied where
  /-- a: activiteiten buiten de werkingssfeer van het Unierecht. -/
  | buitenUnierecht
  /-- b: het gemeenschappelijk buitenlands en veiligheidsbeleid. -/
  | veiligheidsbeleid
  /-- c: "door een natuurlijke persoon bij de uitoefening van een zuiver persoonlijke of huishoudelijke activiteit". Of de
  activiteit zuiver persoonlijk is, is een oordeel. -/
  | huishoudelijk (natuurlijkePersoon zuiverPersoonlijk : Bool)
  /-- d: opsporing en vervolging "door de bevoegde autoriteiten". -/
  | opsporing (bevoegdeAutoriteit : Bool)
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: valt de verwerking echt in dit buitengebied? -/
@[artikel "2" 2]
def Buitengebied.geldt : Buitengebied → Bool
  | .buitenUnierecht | .veiligheidsbeleid => true
  | .huishoudelijk n z => n && z
  | .opsporing b => b

/-- Een bewerking van gegevens, zoals een opname maken, bewaren of doorsturen (art. 2 en 4). -/
@[artikel "2" 1, artikel "4"]
structure Verwerking where
  /-- Art. 4 onder 1: informatie over een geïdentificeerde of identificeerbare natuurlijke persoon. Een herkenbaar beeld of een stem is dat. -/
  identificeerbaar : Bool := true
  /-- Art. 2 lid 1: geheel of gedeeltelijk geautomatiseerd; een digitale camera is dat altijd. -/
  geautomatiseerd : Bool := true
  /-- Art. 2 lid 1: anders alleen als de gegevens in een bestand zijn of komen. -/
  inBestand : Bool := false
  buitengebied : Option Buitengebied := none
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 2: is de verordening van toepassing? -/
@[artikel "2" 1, artikel "2" 2, artikel "4"]
def Verwerking.avgGeldt (v : Verwerking) : Bool :=
  v.identificeerbaar && (v.geautomatiseerd || v.inBestand) && !v.buitengebied.any (·.geldt)

/-- **Een bedrijf kan zich niet op huiselijk gebruik beroepen, een particulier die meer doet dan zuiver persoonlijk gebruik ook niet.**
Beide woorden zijn nodig. -/
theorem art2_huishoudelijk (n z : Bool) :
    ({ buitengebied := some (.huishoudelijk n z) } : Verwerking).avgGeldt = true ↔ n = false ∨ z = false := by
  cases n <;> cases z <;> decide

/-- **Een onherkenbaar beeld valt buiten de verordening, wie het ook maakt.** -/
theorem art4_onherkenbaar (v : Verwerking) (h : v.identificeerbaar = false) : v.avgGeldt = false := by
  simp [Verwerking.avgGeldt, h]

/-- Art. 4 onder 7: wie "alleen of samen met anderen, het doel van en de middelen voor de verwerking" vaststelt, is
verwerkingsverantwoordelijke. -/
@[artikel "4"]
def art4_verantwoordelijk (bepaaltDoel bepaaltMiddelen : Bool) : Bool := bepaaltDoel && bepaaltMiddelen

/-- Art. 4 onder 7, slot: stelt het recht zelf het doel en de middelen vast, dan "kan daarin worden bepaald wie de verwerkingsverantwoordelijke is". -/
@[artikel "4"]
def art4_bijWetAangewezen (rechtBepaaltDoelEnMiddelen aangewezen : Bool) : Bool := rechtBepaaltDoelEnMiddelen && aangewezen

/-- **Alleen het middel kiezen maakt iemand nog niet verantwoordelijk**, en een wet die zwijgt over het doel kan niemand aanwijzen. -/
theorem art4_doelEnMiddelen (d m : Bool) : (art4_verantwoordelijk d m = true ↔ d = true ∧ m = true) ∧ art4_bijWetAangewezen false m = false ∧
    art4_bijWetAangewezen d false = false := by cases d <;> cases m <;> decide

/-- **De verordening geldt tenzij er een uitzondering is**: een gewone digitale opname valt eronder, politiewerk en defensie niet. Een buurtwacht die zelf criminelen zoekt, is geen bevoegde autoriteit en valt er wel onder. -/
theorem art2_buitengebied : let geldt (b : Option Buitengebied) := ({ buitengebied := b } : Verwerking).avgGeldt
    geldt none = true ∧ geldt (some .buitenUnierecht) = false ∧ geldt (some .veiligheidsbeleid) = false ∧ geldt (some (.opsporing true)) = false ∧
    geldt (some (.opsporing false)) = true ∧ ({ geautomatiseerd := false } : Verwerking).avgGeldt = false ∧
    ({ geautomatiseerd := false, inBestand := true } : Verwerking).avgGeldt = true := by decide

/-! ## Toestemming (art. 4 onder 11 en 7) -/

/-- De toestemming van de betrokkene. -/
@[artikel "4", artikel "7" 1, artikel "7" 3]
structure Toestemming where
  vrij : Bool := true
  specifiek : Bool := true
  geinformeerd : Bool := true
  /-- "door middel van een verklaring of een ondubbelzinnige actieve handeling". -/
  actieveHandeling : Bool := true
  /-- Art. 7 lid 1: de verwerkingsverantwoordelijke kan haar aantonen. -/
  aantoonbaar : Bool := true
  /-- Art. 7 lid 3: ingetrokken. Dat raakt alleen wat daarna nog wordt verwerkt. -/
  ingetrokken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4 onder 11 en 7: draagt deze toestemming een verwerking die nu plaatsvindt? -/
@[artikel "4", artikel "7" 1, artikel "7" 3]
def Toestemming.geldig (t : Toestemming) : Bool :=
  t.vrij && t.specifiek && t.geinformeerd && t.actieveHandeling && t.aantoonbaar && !t.ingetrokken

/-- **Wie het alleen weet, heeft nog niet ja gezegd.** Zonder actieve handeling is er geen toestemming, hoe goed iemand ook is
ingelicht. -/
theorem art4_wetenIsGeenToestemming (t : Toestemming) (h : t.actieveHandeling = false) : t.geldig = false := by
  simp [Toestemming.geldig, h]

/-- **Elk vereiste telt**, ook dat de toestemming is te bewijzen en niet is ingetrokken. -/
theorem art7_elkeEis : ({} : Toestemming).geldig = true ∧ ({ vrij := false } : Toestemming).geldig = false ∧
    ({ specifiek := false } : Toestemming).geldig = false ∧ ({ geinformeerd := false } : Toestemming).geldig = false ∧
    ({ aantoonbaar := false } : Toestemming).geldig = false ∧ ({ ingetrokken := true } : Toestemming).geldig = false := by decide

end Wetgeving.AVG
