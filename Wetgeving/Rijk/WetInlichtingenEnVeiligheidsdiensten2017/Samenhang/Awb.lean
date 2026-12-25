import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.Bevoegdheidsregeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Bestuursorgaan
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H10.Slot

/-!
# De Wiv 2017 en de Algemene wet bestuursrecht

De vergelijking van de klachtprocedure met titel 9.2 staat in `H07/Klachten.lean`, die van de geheime stukken met art. 8:29
in `H08/Geheimhouding.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Zijn de commissies bestuursorganen? (art. 1:1) -/

/-- Het college van de Wiv, zoals art. 1:1 lid 2 Awb het noemt. Onder h staan de commissie van toezicht en haar afdelingen,
onder i de toetsingscommissie. -/
@[artikel "32" 1, artikel "97" 1, artikel "97" 2]
def College.staatsorgaan (c : College) : Awb.Art1_1_Staatsorgaan :=
  if c.commissieVanToezicht then .commissieVanToezichtInlichtingendiensten else .toetsingscommissieInzetBevoegdheden

/-- Art. 1:1 lid 2 Awb onder h en i volgt de taakverdeling van de Wiv: wie toestemmingen toetst (art. 32), valt onder i, elke andere
controletaak (art. 97) onder h. -/
theorem staatsorgaan_perTaak (t : Controletaak) :
    t.college.staatsorgaan =
      (if t = .toestemmingToetsen then Awb.Art1_1_Staatsorgaan.toetsingscommissieInzetBevoegdheden
        else Awb.Art1_1_Staatsorgaan.commissieVanToezichtInlichtingendiensten) := by cases t <;> decide

/-- **Tegen een oordeel van de toetsingscommissie of de klachtafdeling staat geen beroep op de bestuursrechter open.** Zij
zijn geen bestuursorgaan, hoewel hun oordeel de minister bindt. -/
theorem commissies_geenBestuursorgaan (t : Controletaak) (h : t.bindend = true) :
    Awb.art1_1_bestuursorgaan true true (.staatsorgaan t.college.staatsorgaan) = false ∧
      (t = .toestemmingToetsen ∨ t = .klachten) := by
  revert h; cases t <;> decide

/-! ## Waar beroep openstaat (art. 145 en bijlage 2) -/

/-- De naam waaronder bijlage 2 bij de Awb deze wet noemt. -/
def bijlagenaam : String := "Wet op de inlichtingen- en veiligheidsdiensten 2017"

/-- Wat een artikel van bijlage 2 over deze wet zegt. -/
def bijlagevermeldingen (l : List Awb.Bijlagevermelding) : List String :=
  (l.filter (·.regeling == bijlagenaam)).map (·.omschrijving)

/-- **Inzage: beide wetten sluiten aan.** De Wiv houdt hoofdstuk 5 binnen de Awb, en bijlage 2 wijst voor precies dat
hoofdstuk een rechtbank aan (art. 6: Den Haag). -/
theorem bijlage2_inzage : Wivbesluit.kennisneming.awbGeldt = true ∧
    bijlagevermeldingen Awb.bijlage2_art6 = ["hoofdstuk 5"] := by decide +kernel

/-- **Kosten: de wetten lopen uiteen.** Art. 145 lid 2 Wiv houdt vijf soorten kostenbesluiten binnen de Awb. Bijlage 2 noemt
er voor de rechtbank Rotterdam (art. 7) en het College van Beroep voor het bedrijfsleven (art. 11) maar één: art. 53 lid 7.
Voor de vier andere geldt de gewone bevoegdheidsregel, tenzij zij als besluiten op grond van de Telecommunicatiewet tellen.
-/
theorem bijlage2_kosten :
    art145_kosten.length = 5 ∧ (Wivbesluit.kosten (54, 6)).awbGeldt = true ∧
      bijlagevermeldingen Awb.bijlage2_art7 = ["artikel 53, zevende lid"] ∧
      bijlagevermeldingen Awb.bijlage2_art11 = ["artikel 53, zevende lid"] := by decide +kernel

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
