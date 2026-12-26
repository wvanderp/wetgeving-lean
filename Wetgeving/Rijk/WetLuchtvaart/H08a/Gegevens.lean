import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet luchtvaart, art. 8a.53a, 8a.60a, 10.19 en 10.36a: gegevens over luchthavens

Bron: BWBR0005555, toestand 1 november 2026. <https://wetten.overheid.nl/BWBR0005555/2026-11-01>

Art. 8a.53a en 10.36a gelden sinds 1 juli 2024: de minister kan gegevens opvragen bij grote luchthavens. Art. 8a.60a geldt sinds 1 juli 2026: bij een
buitenlandse militaire luchthaven blijven dezelfde gegevens geheim als bij een Nederlandse. Wat dit voor een Woo-verzoek betekent, staat in
`Samenhang/WetOpenOverheid.lean`.
-/

namespace Wetgeving.WetLuchtvaart

/-- Wie een luchthaven gebruikt of exploiteert. -/
@[artikel "8a.53a" 1, artikel "10.36a"]
inductive Exploitant where
  | schiphol
  /-- De exploitant van een luchthaven van nationale betekenis. -/
  | nationaleBetekenis
  /-- Art. 1.1 en 10.36a: de houder van een vergunning voor commercieel burgermedegebruik van een militaire luchthaven. -/
  | burgerexploitant
  /-- De exploitant van een andere burgerluchthaven, zoals een regionale luchthaven of een zweefvliegveld. -/
  | andereBurgerluchthaven
  deriving DecidableEq, Repr

/-- Een verzoek van de minister om gegevens. -/
@[artikel "8a.53a" 1]
structure Gegevensverzoek where
  aan : Exploitant
  /-- Het gaat om de exploitatie, de veiligheid, het milieu of het gebruik van de luchthaven. -/
  overDeLuchthaven : Bool
  /-- De gegevens berusten bij de exploitant. -/
  berustBijExploitant : Bool
  /-- Nodig voor de taken en bevoegdheden van de minister bij of krachtens deze wet (oordeel). -/
  noodzakelijkVoorTaak : Bool
  deriving DecidableEq, Repr

/-- Art. 8a.53a lid 1 en art. 10.36a: de exploitant moet de gegevens verstrekken. -/
@[artikel "8a.53a" 1, artikel "10.36a"]
def art8a_53a_moetVerstrekken (v : Gegevensverzoek) : Bool :=
  v.aan != .andereBurgerluchthaven && v.overDeLuchthaven && v.berustBijExploitant && v.noodzakelijkVoorTaak

/-- **Een regionale luchthaven hoeft de minister op grond van deze regel niets te geven**, hoe nodig de gegevens ook zijn. Een burgerexploitant op een
militaire luchthaven moet dat wel. -/
theorem art8a_53a_regionaal (v : Gegevensverzoek) :
    art8a_53a_moetVerstrekken { v with aan := .andereBurgerluchthaven } = false ∧
      art8a_53a_moetVerstrekken { v with aan := .burgerexploitant } = art8a_53a_moetVerstrekken { v with aan := .schiphol } := ⟨rfl, rfl⟩

/-- Art. 8a.53a lid 2: de plicht is nagekomen: op de aangegeven wijze en binnen de termijn die de minister bepaalt, als die redelijk is. -/
@[artikel "8a.53a" 2]
def art8a_53a_nagekomen (v : Gegevensverzoek) (opAangegevenWijze : Bool) (termijnRedelijk : Bool) (uiterlijk : Dag) (verstrektOp : Option Dag) : Bool :=
  !art8a_53a_moetVerstrekken v || (opAangegevenWijze && (!termijnRedelijk || verstrektOp.any (· ≤ uiterlijk)))

/-- **Een dag te laat is te laat, maar alleen als de minister een redelijke termijn gaf.** Wie niets hoeft te verstrekken, kan ook niet te laat zijn. -/
theorem art8a_53a_teLaat (v : Gegevensverzoek) (h : art8a_53a_moetVerstrekken v = true) (uiterlijk : Dag) :
    art8a_53a_nagekomen v true true uiterlijk (some uiterlijk) = true ∧ art8a_53a_nagekomen v true true uiterlijk (some (uiterlijk + 1)) = false ∧
      art8a_53a_nagekomen v true false uiterlijk (some (uiterlijk + 1)) = true ∧
      art8a_53a_nagekomen { v with aan := .andereBurgerluchthaven } false true uiterlijk none = true := by
  have h2 : art8a_53a_moetVerstrekken { v with aan := .andereBurgerluchthaven } = false := rfl
  have h3 : ¬ uiterlijk + 1 ≤ uiterlijk := Nat.not_succ_le_self uiterlijk
  simp [art8a_53a_nagekomen, h, h2, h3]

/-- Art. 8a.53a lid 3: waarvoor de minister de gegevens gebruikt. -/
@[artikel "8a.53a" 3]
def art8a_53a_lid3_magGebruiken (voorTaakKrachtensDezeWet : Bool) : Bool := voorTaakKrachtensDezeWet

/-- **De minister mag niet meer gebruiken dan zij mag vragen.** Gegevens die nodig zijn voor een taak uit een andere wet, hoeft de exploitant niet te geven, en
heeft de minister ze al, dan mag zij ze daar niet voor gebruiken. -/
theorem art8a_53a_doelbinding (v : Gegevensverzoek) (h : v.noodzakelijkVoorTaak = false) :
    art8a_53a_moetVerstrekken v = false ∧ art8a_53a_lid3_magGebruiken v.noodzakelijkVoorTaak = false := by
  simp [art8a_53a_moetVerstrekken, art8a_53a_lid3_magGebruiken, h]

/-- Gegevens over een luchthaven, voor de geheimhouding. -/
@[artikel "10.19", artikel "8a.60a"]
structure Luchthavengegeven where
  militair : Bool
  /-- Het beperkingengebied ligt er vanwege een luchthaven over de grens (art. 8a.54), zoals Geilenkirchen. -/
  buitenlands : Bool
  /-- Over geluidsbelasting, extern veiligheidsrisico of lokale luchtverontreiniging, en bij algemene maatregel van bestuur aangewezen. -/
  aangewezen : Bool
  deriving DecidableEq, Repr

/-- Art. 10.19: aangewezen gegevens over een Nederlandse militaire luchthaven zijn niet openbaar. -/
@[artikel "10.19"]
def art10_19_nietOpenbaar (g : Luchthavengegeven) : Bool := g.militair && !g.buitenlands && g.aangewezen

/-- Art. 8a.60a: art. 10.19 geldt ook bij een besluit beperkingengebied voor een buitenlandse militaire luchthaven. -/
@[artikel "8a.60a"]
def art8a_60a_nietOpenbaar (g : Luchthavengegeven) : Bool := g.militair && g.buitenlands && g.aangewezen

/-- **Voor de geheimhouding maakt de grens niet meer uit.** Sinds 1 juli 2026 zijn aangewezen gegevens over elke militaire luchthaven niet openbaar, en over
een burgerluchthaven nooit op deze grond. -/
theorem art8a_60a_grensMaaktNietUit (g : Luchthavengegeven) :
    (art10_19_nietOpenbaar g || art8a_60a_nietOpenbaar g) = (g.militair && g.aangewezen) := by
  rcases g with ⟨m, b, a⟩; cases m <;> cases b <;> cases a <;> rfl

end Wetgeving.WetLuchtvaart
