import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 8 en 9: corporaties en vertegenwoordiging (art. 10:117 t/m 10:121 en 10:123 t/m 10:125)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Art. 10:122 staat in `Corporatie.lean`. De Wet op de formeel buitenlandse vennootschappen en het Haags Vertegenwoordigingsverdrag 1978 hebben
geen map; de EU-lijsten van art. 10:123 staan niet in Lean, dus of iemand erop staat, is een feit.

Gekozen lezingen:
- Art. 10:118: de zetel telt; het centrum van optreden alleen "bij gebreke daarvan". Zegt geen van beide de staat van oprichting, dan zegt het
  artikel niets.
- Art. 10:121: de aansprakelijkheid van art. 2:149 (commissarissen) is die van art. 2:138 overeenkomstig; de regel rekent met het bestuur.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wat art. 10:117 onder a een corporatie noemt: een vennootschap, vereniging, coöperatie, onderlinge waarborgmaatschappij, stichting "en ieder
ander als zelfstandige eenheid of organisatie naar buiten optredend lichaam en samenwerkingsverband". -/
inductive Corporatiesoort where
  | vennootschap | vereniging | cooperatie | onderlingeWaarborgmaatschappij | stichting
  /-- Iets anders; `treedtZelfstandigOp`: het treedt als zelfstandige eenheid of organisatie naar buiten op. -/
  | anders (treedtZelfstandigOp : Bool)
  deriving DecidableEq, Repr

@[artikel "10:117"]
def art10_117_corporatie : Corporatiesoort → Bool
  | .anders b => b
  | _ => true

/-- **Ook een samenwerkingsverband zonder rechtspersoonlijkheid telt,** als het zelfstandig naar buiten optreedt. -/
theorem art10_117_ruim : art10_117_corporatie (.anders true) = true ∧ art10_117_corporatie (.anders false) = false ∧
    art10_117_corporatie .stichting = true := by decide

/-- Art. 10:117 onder b: een functionaris is geen orgaan, maar is bevoegd de corporatie te vertegenwoordigen krachtens het toepasselijke recht en
haar statuten of samenwerkingsovereenkomst. -/
@[artikel "10:117"]
def art10_117_functionaris (orgaan bevoegdNaarRecht bevoegdNaarStatuten : Bool) : Bool := !orgaan && bevoegdNaarRecht && bevoegdNaarStatuten

/-- Een orgaan is geen functionaris, en alleen het recht of alleen de statuten is niet genoeg. -/
theorem art10_117_functionaris_grenzen : art10_117_functionaris false true true = true ∧ art10_117_functionaris true true true = false ∧
    art10_117_functionaris false false true = false ∧ art10_117_functionaris false true false = false := by decide

/-- Art. 10:118: het recht van de staat van oprichting, als de statutaire zetel (`zetel`) of bij gebreke daarvan het centrum van optreden bij de
oprichting daar ligt. `none`: het artikel wijst niets aan. -/
@[artikel "10:118"]
def art10_118_recht (opgerichtNaar : Staat) (zetel centrum : Option Staat) : Option Staat :=
  if (zetel <|> centrum) = some opgerichtNaar then some opgerichtNaar else none

/-- **Het centrum van optreden telt pas zonder zetel.** -/
theorem art10_118_zetelVoor : art10_118_recht "A" (some "B") (some "A") = none ∧ art10_118_recht "A" (some "A") (some "B") = some "A" ∧
    art10_118_recht "A" none (some "A") = some "A" ∧ art10_118_recht "A" none none = none := by decide

/-- De onderwerpen van art. 10:119, onder a tot en met f. -/
inductive Corporatieonderwerp where
  | rechtspersoonlijkheid | inwendigBestel | vertegenwoordiging | aansprakelijkheidJegensCorporatie | aansprakelijkheidNaast | beeindiging
  deriving DecidableEq, Repr

/-- Art. 10:119: het recht van de corporatie beheerst de oprichting en deze onderwerpen. Dat recht is voor elk onderwerp hetzelfde. -/
@[artikel "10:119"]
def art10_119_recht (corporatierecht : Staat) (_onderwerp : Corporatieonderwerp) : Staat := corporatierecht

/-- **Eén corporatie, één recht:** bestel en aansprakelijkheid kunnen niet uiteenlopen. -/
theorem art10_119_eenheid (s : Staat) (a b : Corporatieonderwerp) : art10_119_recht s a = art10_119_recht s b := rfl

/-- Een verplaatsing van de statutaire zetel (art. 10:120). -/
structure Zetelverplaatsing where
  oud : Staat
  nieuw : Staat
  /-- De corporatie bezit rechtspersoonlijkheid. -/
  rechtspersoon : Bool := true
  /-- Beide rechten erkennen op dat tijdstip het voortbestaan als rechtspersoon. -/
  oudErkent : Bool
  nieuwErkent : Bool
  /-- Volgens het recht van de nieuwe zetel blijft het oude recht op de onderwerpen van art. 10:119 van toepassing. -/
  nieuwVerwijstTerug : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:120, eerste zin: ook Nederland erkent het voortbestaan. -/
@[artikel "10:120"]
def Zetelverplaatsing.voortbestaanErkend (z : Zetelverplaatsing) : Bool := z.rechtspersoon && z.oudErkent && z.nieuwErkent

/-- Art. 10:120, tweede zin: vanaf de verplaatsing beheerst het recht van de nieuwe zetel de onderwerpen van art. 10:119, behoudens als dat recht
zelf het oude recht toepasselijk laat. `none`: het artikel zegt niets, omdat het voortbestaan niet wordt erkend. -/
@[artikel "10:120"]
def Zetelverplaatsing.recht (z : Zetelverplaatsing) (onderwerp : Corporatieonderwerp) : Option Staat :=
  if z.voortbestaanErkend then some (art10_119_recht (if z.nieuwVerwijstTerug then z.oud else z.nieuw) onderwerp) else none

/-- **Beide staten moeten het voortbestaan erkennen,** anders helpt Nederland niet. -/
theorem art10_120_beide : let z : Zetelverplaatsing := { oud := "A", nieuw := "B", oudErkent := true, nieuwErkent := true }
    z.recht .beeindiging = some "B" ∧ { z with nieuwVerwijstTerug := true }.recht .beeindiging = some "A" ∧
    { z with oudErkent := false }.recht .beeindiging = none ∧ { z with nieuwErkent := false }.recht .beeindiging = none ∧
    { z with rechtspersoon := false }.recht .beeindiging = none := by decide

/-- Art. 10:121 lid 1: bij een buitenlandse corporatie (art. 10:118 of 10:120) die hier aan de vennootschapsbelasting is onderworpen en hier failliet
gaat, gelden art. 2:138 en 2:149 toch: ook wie de in Nederland verrichte werkzaamheden leidt, is aansprakelijk als bestuurder. -/
@[artikel "10:121" 1]
def art10_121_aansprakelijk (buitenlandsRecht vennootschapsbelastingplichtig failliet bestuurderOfLeiding : Bool) (b : Bestuursbeleid) : Bool :=
  buitenlandsRecht && vennootschapsbelastingplichtig && failliet && bestuurderOfLeiding && b.aansprakelijk

/-- **Wat art. 10:119 d aan het buitenlandse recht laat, neemt art. 10:121 terug,** maar alleen met Nederlandse belastingplicht, een
faillissement hier en de maatstaf van art. 2:138. -/
theorem art10_121_voorwaarden (b : Bestuursbeleid) :
    art10_121_aansprakelijk true true true true b = b.aansprakelijk ∧ art10_121_aansprakelijk true false true true b = false ∧
    art10_121_aansprakelijk true true false true b = false ∧ art10_121_aansprakelijk false true true true b = false ∧
    art10_121_aansprakelijk true true true false b = false := by
  simp [art10_121_aansprakelijk]

/-- Art. 10:121 lid 2: de rechtbank die het faillissement uitsprak, is bevoegd. -/
@[artikel "10:121" 2]
def art10_121_lid2_rechtbank (faillissementDoor : String) (aangesprokenBij : String) : Bool := faillissementDoor == aangesprokenBij

theorem art10_121_lid2 : art10_121_lid2_rechtbank "Rotterdam" "Rotterdam" = true ∧ art10_121_lid2_rechtbank "Rotterdam" "Amsterdam" = false := by
  decide

/-- Op welke lijst een corporatie staat (art. 10:123). -/
structure Sanctielijsten where
  /-- De lijst van art. 2 lid 3 van Verordening (EG) nr. 2580/2001. -/
  verordening2580 : Bool := false
  /-- Bijlage I van Verordening (EG) nr. 881/2002. -/
  verordening881 : Bool := false
  /-- Vermeld in de bijlage bij Gemeenschappelijk Standpunt 2001/931. -/
  standpunt931 : Bool := false
  /-- Daar met een ster aangemerkt. -/
  metSter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:123: een corporatie die geen Nederlandse rechtspersoon is en op een van de lijsten staat (bij het standpunt: met een ster), is van
rechtswege verboden. -/
@[artikel "10:123"]
def art10_123_verboden (nederlandseRechtspersoon : Bool) (l : Sanctielijsten) : Bool :=
  !nederlandseRechtspersoon && (l.verordening2580 || l.verordening881 || (l.standpunt931 && l.metSter))

/-- Art. 10:123: wie verboden is, mag geen rechtshandelingen verrichten. -/
@[artikel "10:123"]
def art10_123_bevoegd (nederlandseRechtspersoon : Bool) (l : Sanctielijsten) : Bool := !art10_123_verboden nederlandseRechtspersoon l

/-- **Vermelding in het standpunt zonder ster is niet genoeg,** en een Nederlandse rechtspersoon valt er niet onder. -/
theorem art10_123_ster : art10_123_verboden false { standpunt931 := true } = false ∧
    art10_123_verboden false { standpunt931 := true, metSter := true } = true ∧ art10_123_bevoegd false { verordening881 := true } = false ∧
    art10_123_verboden true { verordening2580 := true } = false := by decide

/-- Art. 10:124: de titel laat de Wet op de formeel buitenlandse vennootschappen onverlet. `wfbv`: wat die wet bepaalt. -/
@[artikel "10:124"]
def art10_124_voorrang {α : Type} (wfbv : Option α) (titel : α) : α := wfbv.getD titel

theorem art10_124 : art10_124_voorrang (some "W") "T" = "W" ∧ art10_124_voorrang none "T" = "T" := by decide

/-! ## Vertegenwoordiging (art. 10:125) -/

/-- Art. 10:125: het Haags Vertegenwoordigingsverdrag 1978 wijst het recht aan (`volgensVerdrag`); het geldt voor Nederland niet voor
vertegenwoordiging inzake verzekeringen. `none`: dit artikel wijst niets aan. -/
@[artikel "10:125" 1, artikel "10:125" 2]
def art10_125_recht (volgensVerdrag : Staat) (inzakeVerzekeringen : Bool) : Option Staat :=
  if inzakeVerzekeringen then none else some volgensVerdrag

/-- Bij verzekeringen zegt Boek 10 niets. -/
theorem art10_125_verzekering (s : Staat) : art10_125_recht s true = none ∧ art10_125_recht s false = some s := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
