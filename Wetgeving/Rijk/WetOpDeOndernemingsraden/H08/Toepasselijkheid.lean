import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Advies
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H07b.Overheid

/-!
# Wet op de ondernemingsraden, hoofdstuk VIII (art. 47 en 49–53c): voor wie geldt de wet niet, en wie regelt de rest?

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

Art. 48 (voorlopig reglement) staat in `H03/Werkwijze.lean`. Art. 53 lid 4 wijzigt alleen andere wetten en art. 54 geeft de citeertitel en de inwerkingtreding.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- Voor wie de wet een uitzondering maakt (art. 53–53c). -/
@[artikel "53" 1, artikel "53" 2, artikel "53" 3, artikel "53a", artikel "53b", artikel "53c"]
inductive Uitgezonderde where
  /-- Art. 53 lid 1: openbare academische ziekenhuizen, KNAW, Koninklijke Bibliotheek en NWO. `teruggebracht`: een algemene maatregel van bestuur heft de uitzondering op (lid
  2); `zonder7b`: en laat daarbij hoofdstuk VII B weg. -/
  | onderzoeksinstelling (teruggebracht zonder7b : Bool)
  /-- Art. 53 lid 1, tweede volzin: een bekostigde instelling voor hoger onderwijs; `gekozen`: haar bestuur koos volgens de onderwijswet voor deze wet. -/
  | hogerOnderwijs (gekozen : Bool)
  /-- Art. 53 lid 3: een openbare instelling als bedoeld in de Wet educatie en beroepsonderwijs. -/
  | openbaarBeroepsonderwijs
  /-- Art. 53a: het Ministerie van Defensie en alles wat eronder valt. -/
  | defensie
  /-- Art. 53b: rechterlijke ambtenaren bij de Hoge Raad. -/
  | hogeRaad
  /-- Art. 53c: leden van de Raad van State en de Algemene Rekenkamer, en de ombudsmannen. -/
  | hoogCollege
  | geen
  deriving DecidableEq, Repr

vereist WetHogerOnderwijsEnWetenschappelijkOnderzoek art "9.30" lid 1 voor Uitgezonderde omdat "art. 53 lid 1: een universiteit kiest of deze wet geldt"
vereist WetHogerOnderwijsEnWetenschappelijkOnderzoek art "10.16a" lid 1 voor Uitgezonderde omdat "art. 53 lid 1: een hogeschool kiest of deze wet geldt"
vereist WetEducatieEnBeroepsonderwijs art "1.1.1" voor Uitgezonderde omdat "art. 53 lid 3: wat een openbare instelling is"

/-- Art. 53–53c: de wet is van toepassing. -/
@[artikel "53" 1, artikel "53" 2, artikel "53a", artikel "53b", artikel "53c"]
def Uitgezonderde.wetGeldt : Uitgezonderde → Bool
  | .onderzoeksinstelling teruggebracht _ => teruggebracht
  | .hogerOnderwijs gekozen => gekozen
  | .defensie | .hogeRaad | .hoogCollege => false
  | .openbaarBeroepsonderwijs | .geen => true

/-- Art. 53 lid 1–3: hoofdstuk VII B is van toepassing. -/
@[artikel "53" 1, artikel "53" 2, artikel "53" 3]
def Uitgezonderde.hoofdstuk7bGeldt (u : Uitgezonderde) (o : Overheidsonderneming) : Bool :=
  u.wetGeldt && o.hoofdstuk7bGeldt && match u with
    | .onderzoeksinstelling _ zonder7b => !zonder7b
    | .hogerOnderwijs _ | .openbaarBeroepsonderwijs => false
    | _ => true

/-- **Een openbare universiteit of mbo-school telt als gewone onderneming**: ook als de wet er geldt, blijven de bijzondere regels voor de overheid weg. -/
theorem onderwijs_zonder7b (g : Bool) (o : Overheidsonderneming) : (Uitgezonderde.hogerOnderwijs g).hoofdstuk7bGeldt o = false ∧
    Uitgezonderde.openbaarBeroepsonderwijs.hoofdstuk7bGeldt o = false ∧ Uitgezonderde.openbaarBeroepsonderwijs.wetGeldt = true := by
  cases g <;> cases ho : o.hoofdstuk7bGeldt <;> simp [Uitgezonderde.hoofdstuk7bGeldt, Uitgezonderde.wetGeldt]

/-- De bijzondere regels voor de overheid gelden nooit waar de wet zelf niet geldt; voor Defensie is er dus helemaal niets. -/
theorem overheidsregels_volgenWet (u : Uitgezonderde) (o : Overheidsonderneming) (h : u.wetGeldt = false) : u.hoofdstuk7bGeldt o = false := by
  simp [Uitgezonderde.hoofdstuk7bGeldt, h]

/-- De plicht van art. 2 voor wie onder de wet valt (art. 2 met 53–53c). -/
@[artikel "2" 1, artikel "53a"]
def Uitgezonderde.raadVerplicht (u : Uitgezonderde) (o : Onderneming) (d : Dag) : Bool := u.wetGeldt && o.wettelijkVerplicht d

/-- **Een kazerne met duizend mensen hoeft geen ondernemingsraad, een ministerie met vijftig wel.** -/
theorem defensie_geenRaad (d : Dag) : Uitgezonderde.defensie.raadVerplicht { personen := 1000 } d = false ∧ Uitgezonderde.geen.raadVerplicht { personen := 50 } d = true := by
  simp [Uitgezonderde.raadVerplicht, Uitgezonderde.wetGeldt, Onderneming.wettelijkVerplicht, Ontheffingsstand.vrijOp, grensOndernemingsraad]

/-- Een lagere regeling die de wet mogelijk maakt. -/
@[artikel "8" 2, artikel "31a" 5, artikel "39" 1, artikel "40" 2, artikel "47", artikel "53" 2]
inductive Uitvoeringsregeling where
  /-- Art. 8 lid 2. -/
  | reglementsverordening
  /-- Art. 31a lid 5: vervangende gegevens. -/
  | vervangendeGegevens
  /-- Art. 39 lid 1. -/
  | werkwijzeBedrijfscommissies
  /-- Art. 40 lid 2: het verslag van de bedrijfscommissies. -/
  | verslaggeving
  /-- Art. 47: "ter bevordering van een goede uitvoering van deze wet". -/
  | goedeUitvoering
  /-- Art. 53 lid 2. -/
  | terugbrengenInstelling
  deriving DecidableEq, Repr

/-- Wie een uitvoeringsregeling vaststelt. -/
@[artikel "8" 2, artikel "31a" 5, artikel "39" 1, artikel "40" 2, artikel "47", artikel "53" 2]
inductive Regelgever where
  | raad | minister | regering
  deriving DecidableEq, Repr

@[artikel "8" 2, artikel "31a" 5, artikel "39" 1, artikel "40" 2, artikel "47", artikel "53" 2]
def Uitvoeringsregeling.gever : Uitvoeringsregeling → Regelgever
  | .reglementsverordening | .werkwijzeBedrijfscommissies => .raad
  | .verslaggeving => .minister
  | .vervangendeGegevens | .goedeUitvoering | .terugbrengenInstelling => .regering

/-- Een verordening van de Raad hoort bij een bevoegdheid die bij de overheid naar de minister van Binnenlandse Zaken gaat (art. 46d onder d en f). -/
@[artikel "46d"]
def Uitvoeringsregeling.bevoegdheid : Uitvoeringsregeling → Option RaadBevoegdheid
  | .reglementsverordening => some .reglementsverordening
  | .werkwijzeBedrijfscommissies => some .werkwijzeRegelen
  | _ => none

/-- **Voor ambtenaren stelt de Raad geen regels.** Elke regeling die de wet aan de Raad geeft, is bij de overheid voor de minister. -/
theorem raad_geenRegelsOverheid (u : Uitvoeringsregeling) : u.gever = .raad ↔ u.bevoegdheid.any (·.naarMinisterBZK) = true := by cases u <;> decide

/-- Wie inlichtingen moet geven aan de ambtenaar die de minister aanwijst (art. 49). -/
@[artikel "49" 1, artikel "49" 2]
inductive Inlichtingenplichtige where
  /-- `verplicht`: op hem rust de plicht een ondernemingsraad in te stellen. -/
  | ondernemer (verplicht : Bool)
  | ondernemingsraad
  /-- Lid 2: een centrale raad of groepsraad, of wie hem instelde. -/
  | centraalNiveau
  | personeelslid
  deriving DecidableEq, Repr

/-- Art. 49: desgevraagd inlichtingen over het instellen en het functioneren van de raden. -/
@[artikel "49" 1, artikel "49" 2]
def Inlichtingenplichtige.plicht : Inlichtingenplichtige → Bool
  | .ondernemer verplicht => verplicht
  | .ondernemingsraad | .centraalNiveau => true
  | .personeelslid => false

/-- Ook de raad zelf moet antwoorden, en een ondernemer die geen raad hoeft te hebben niet. -/
theorem inlichtingen_ookRaad (o : Onderneming) (d : Dag) (h : o.personen < 50) :
    (Inlichtingenplichtige.ondernemer (o.wettelijkVerplicht d)).plicht = false ∧ Inlichtingenplichtige.ondernemingsraad.plicht = true := by
  simp [Inlichtingenplichtige.plicht, Onderneming.wettelijkVerplicht, grensOndernemingsraad, Nat.not_le.2 h]

/-- Naar welk artikel over eigenrisicodragen art. 25 lid 1 onder m verwijst (art. 50). -/
@[artikel "50"]
inductive Eigenrisicoverwijzing where
  /-- Art. 40 lid 1 Wet financiering sociale verzekeringen. -/
  | artikel40
  /-- "artikel 122d, tweede lid" -/
  | artikel122d
  deriving DecidableEq, Repr

vereist WetFinancieringSocialeVerzekeringen art "40" lid 1 voor Eigenrisicoverwijzing omdat "art. 25 lid 1 onder m, zoals art. 50 het voor 2006 en 2007 wijzigde"

/-- Art. 50: alleen in 2006 en 2007 werd art. 25 lid 1 onder m anders gelezen. De bepaling is uitgewerkt. -/
@[artikel "50", artikel "25" 1]
def art50_verwijzing (besluit : Datum) : Eigenrisicoverwijzing := if besluit.jaar = 2006 ∨ besluit.jaar = 2007 then .artikel122d else .artikel40

/-- **Voor een besluit van nu doet art. 50 niets meer**, en over eigenrisicodragen blijft advies nodig. -/
theorem art50_uitgewerkt (d : Datum) (h : 2008 ≤ d.jaar) : art50_verwijzing d = .artikel40 ∧ Adviesonderwerp.eigenRisico.adviesplichtig = true := by
  refine ⟨?_, rfl⟩
  have : ¬ (d.jaar = 2006 ∨ d.jaar = 2007) := by omega
  simp [art50_verwijzing, this]

/-- Krachtens welke wet een bedrijfscommissie bestaat (art. 51). -/
@[artikel "51"]
inductive Instellingswet where
  | wet1950 | dezeWet
  deriving DecidableEq, Repr

/-- Art. 51: een commissie die krachtens de wet van 1950 is ingesteld, geldt als ingesteld krachtens deze wet. -/
@[artikel "51"]
def Instellingswet.geldtAls : Instellingswet → Instellingswet := fun _ => .dezeWet

/-- Er zijn dus geen twee soorten bedrijfscommissies. -/
theorem art51_eenSoort (a b : Instellingswet) : a.geldtAls = b.geldtAls := rfl

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Alleen een personeelslid, en een ondernemer zonder plicht, hoeft de ambtenaar niets te vertellen. -/
theorem inlichtingen_wie (i : Inlichtingenplichtige) : i.plicht = false ↔ i = .personeelslid ∨ i = .ondernemer false := by
  cases i with
  | ondernemer v => cases v <;> decide
  | _ => decide

/-- Een onderzoeksinstelling die de regering terugbrengt onder de wet, houdt de regels voor de overheid, tenzij het besluit die uitzondert; een universiteit kiest zelf. -/
theorem onderzoeksinstelling_terug (t z : Bool) : (Uitgezonderde.onderzoeksinstelling t z).wetGeldt = t ∧ (Uitgezonderde.onderzoeksinstelling true z).hoofdstuk7bGeldt ⟨true, false⟩ = !z ∧
    (Uitgezonderde.hogerOnderwijs t).wetGeldt = t ∧ Uitgezonderde.hogeRaad.wetGeldt = false ∧ Uitgezonderde.hoogCollege.wetGeldt = false := by cases t <;> cases z <;> decide

end Wetgeving.WetOpDeOndernemingsraden
