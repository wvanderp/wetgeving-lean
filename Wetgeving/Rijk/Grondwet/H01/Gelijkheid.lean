import Wetgeving.Rijk.Grondwet.H01.Grondslag

/-!
# Grondwet, art. 1–5: gelijkheid, Nederlanderschap, openbare dienst, kiesrecht en petitie

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

/-! ## Art. 1: gelijke behandeling en discriminatie -/

/-- Art. 1, tweede zin: de genoemde gronden en "welke grond dan ook". -/
@[artikel "1"]
inductive Discriminatiegrond where
  | godsdienst | levensovertuiging | politiekeGezindheid | ras | geslacht | handicap | seksueleGerichtheid
  | andere
  deriving DecidableEq, Repr

/-- Een behandeling, getoetst aan art. 1. Of gevallen gelijk zijn en of onderscheid discriminatie is, zijn open normen. -/
@[artikel "1"]
structure Behandeling where
  /-- "Allen die zich in Nederland bevinden": nationaliteit en verblijfsrecht doen niet ter zake. -/
  inNederland : Bool
  gelijkeGevallen : Bool
  gelijkBehandeld : Bool
  /-- De grond waarop onderscheid wordt gemaakt, als dat gebeurt. -/
  onderscheid : Option Discriminatiegrond := none
  /-- Voor het onderscheid bestaat een voldoende rechtvaardiging, zodat het geen discriminatie is. -/
  gerechtvaardigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1, eerste zin: "Allen die zich in Nederland bevinden, worden in gelijke gevallen gelijk behandeld." -/
@[artikel "1"]
def art1_gelijkheid (b : Behandeling) : Bool := !(b.inNederland && b.gelijkeGevallen) || b.gelijkBehandeld

/-- Art. 1, tweede zin: "Discriminatie wegens [de genoemde gronden] of op welke grond dan ook, is niet toegestaan." -/
@[artikel "1"]
def art1_discriminatie (b : Behandeling) : Bool := b.onderscheid.isSome && !b.gerechtvaardigd

/-- Art. 1: de behandeling mag. -/
@[artikel "1"]
def art1_toegestaan (b : Behandeling) : Bool := art1_gelijkheid b && !art1_discriminatie b

/-- De opsomming van gronden begrenst het verbod niet: verwissel de grond en de uitkomst blijft gelijk. Handicap en
seksuele gerichtheid, in 2023 toegevoegd, vielen dus al onder "welke grond dan ook". -/
theorem art1_grondMaaktNietUit (b : Behandeling) (g h : Discriminatiegrond) :
    art1_toegestaan { b with onderscheid := some g } = art1_toegestaan { b with onderscheid := some h } := rfl

/-- De tweede zin herhaalt de beperking "in Nederland" niet: discriminatie blijft verboden tegenover iemand elders. -/
theorem art1_discriminatieBuitenNederland (b : Behandeling) (h : art1_discriminatie b = true) :
    art1_toegestaan { b with inNederland := false } = false := by
  simp_all [art1_toegestaan, art1_discriminatie]

/-! ## Art. 2: Nederlanderschap, vreemdelingen, uitlevering en vertrek -/

/-- Art. 2 lid 1: "De wet regelt wie Nederlander is." -/
@[artikel "2" 1]
def art2_lid1_nederlanderschap : Opdracht := ⟨.regelen, true⟩

vereist RijkswetNederlanderschap voor art2_lid1_nederlanderschap omdat "wie Nederlander is"

/-- Art. 2 lid 2: "De wet regelt de toelating en de uitzetting van vreemdelingen." -/
@[artikel "2" 2]
def art2_lid2_vreemdelingen : Opdracht := ⟨.regelen, true⟩

vereist Vreemdelingenwet2000 art "8" voor art2_lid2_vreemdelingen omdat "rechtmatig verblijf"
vereist Vreemdelingenwet2000 art "63" voor art2_lid2_vreemdelingen omdat "uitzetting"

/-- Art. 2 lid 3: "Uitlevering kan slechts geschieden krachtens verdrag. Verdere voorschriften omtrent uitlevering
worden bij de wet gegeven." Een wet alleen is dus niet genoeg. -/
@[artikel "2" 3]
def art2_lid3_uitleveringToegestaan (krachtensVerdrag voorschriftenNageleefd : Bool) : Bool :=
  krachtensVerdrag && voorschriftenNageleefd

/-- Art. 2 lid 3, tweede zin: de verdere voorschriften komen van de formele wetgever. -/
@[artikel "2" 3]
def art2_lid3_voorschriften : Opdracht := ⟨.wetZelf, true⟩

vereist Uitleveringswet art "2" voor art2_lid3_uitleveringToegestaan omdat "uitlevering alleen krachtens een verdrag"
vereist Uitleveringswet voor art2_lid3_voorschriften omdat "de verdere voorschriften"

/-- Art. 2 lid 4: "Ieder heeft het recht het land te verlaten, behoudens in de gevallen, bij de wet bepaald."
`gevalBepaaldBij` zegt wie het geval heeft aangewezen waarin iemand niet weg mag. -/
@[artikel "2" 4]
def art2_lid4_magVertrekken (gevalBepaaldBij : Grondslag) : Bool := !bijDeWet gevalBepaaldBij

/-- Een lagere regeling, zoals een ministeriële regeling, kan niemand het vertrek beletten. -/
theorem art2_lid4_lagereRegeling : art2_lid4_magVertrekken .krachtensWet = true := rfl

/-! ## Art. 3 en 4: openbare dienst en algemeen vertegenwoordigende organen -/

/-- Art. 3: "Alle Nederlanders zijn op gelijke voet in openbare dienst benoembaar."

Interpretatiekeuze: "op gelijke voet" sluit eisen van geschiktheid niet uit, wel elk ander onderscheid tussen
Nederlanders. Over niet-Nederlanders zegt het artikel niets: zij mogen worden benoemd en ook geweigerd. -/
@[artikel "3"]
def art3_weigeringToegestaan (nederlander wegensOngeschiktheid : Bool) : Bool := !nederlander || wegensOngeschiktheid

/-- De vertegenwoordigende organen die de Grondwet of een andere regeling kent. -/
@[artikel "4"]
inductive Orgaan where
  | tweedeKamer | eersteKamer | provincialeStaten | gemeenteraad
  /-- De eilandsraad van Bonaire, Sint Eustatius of Saba (art. 132a lid 2 en art. 125). -/
  | eilandsraad
  /-- Het algemeen bestuur van een waterschap (art. 133). -/
  | waterschapsbestuur
  deriving DecidableEq, Repr

/-- Art. 4: is het een algemeen vertegenwoordigend orgaan? Een waterschap heeft een beperkte taak en valt erbuiten. -/
@[artikel "4"]
def art4_algemeenVertegenwoordigend : Orgaan → Bool
  | .waterschapsbestuur => false
  | _ => true

/-- Art. 4: "behoudens bij de wet gestelde beperkingen en uitzonderingen". Mag een regeling met grondslag `g` het
kiesrecht van een Nederlander voor dit orgaan beperken? Voor de Staten-Generaal begrenzen art. 54 en 56 dat verder. -/
@[artikel "4"]
def art4_beperkingToegestaan (o : Orgaan) (g : Grondslag) : Bool := !art4_algemeenVertegenwoordigend o || bijDeWet g

/-- Een gemeente kan niet zelf bepalen dat Nederlanders voor haar raad niet mogen stemmen. -/
example : art4_beperkingToegestaan .gemeenteraad .krachtensWet = false := rfl

/-! ## Art. 5: petitie -/

/-- Art. 5: "Ieder heeft het recht verzoeken schriftelijk bij het bevoegd gezag in te dienen." -/
@[artikel "5"]
def art5_beschermd (schriftelijk bijBevoegdGezag : Bool) : Bool := schriftelijk && bijBevoegdGezag

/-- Art. 5 noemt geen beperkingen. Geen enkele grondslag, ook een wet niet, kan het recht dus inperken. -/
@[artikel "5"]
def art5_beperkingToegestaan (_ : Grondslag) : Bool := false

end Wetgeving.Grondwet
