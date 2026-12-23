import Basis.Verwijzing
/-!
# Regeling voertuigen, art. 1.1: kampeerwagen

Bron: BWBR0025798, toestand 1 januari 2024 (`BWBR0025798_2024-01-01_0.xml` uit de BWB-repository),
geldend op de peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0025798/2024-02-09>

Art. 1 RVV 1990 verwijst voor "kampeerwagen" naar deze omschrijving. Alleen dit begrip is hier
uitgewerkt.
-/

namespace Wetgeving.RegelingVoertuigen

/-- De inrichting van een voertuig, voor zover art. 1.1 haar gebruikt. "Vast" betekent: vast in het
woongedeelte bevestigd. -/
structure Woongedeelte where
  /-- Onder a: "tafel, die eventueel eenvoudig te verwijderen is". -/
  tafel : Bool := false
  /-- Onder b. -/
  vasteStoelen : Bool := false
  /-- Onder c: eventueel "door de stoelen om te vormen". -/
  vasteSlaapgelegenheid : Bool := false
  /-- Onder d. -/
  vasteKookvoorzieningen : Bool := false
  /-- Onder e. -/
  vasteOpbergmogelijkheden : Bool := false
  deriving DecidableEq, Repr

/-- De kenmerken voor "kampeerwagen". -/
structure Kampeerkenmerken where
  /-- `none`: het voertuig heeft geen woongedeelte. -/
  woongedeelte : Option Woongedeelte := none
  /-- Voertuig voor speciale doeleinden van de voertuigcategorie M met subcategorie SA (volgens de
  goedkeuring en registratie). -/
  categorieMSubcategorieSA : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1, kampeerwagen: een voertuig met een woongedeelte "met ten minste" de uitrusting onder
a–e, en "in ieder geval" een voertuig van categorie M met subcategorie SA. -/
@[artikel "1.1"]
def art1_1_kampeerwagen (k : Kampeerkenmerken) : Bool :=
  k.categorieMSubcategorieSA || k.woongedeelte.any fun w =>
    w.tafel && w.vasteStoelen && w.vasteSlaapgelegenheid && w.vasteKookvoorzieningen &&
      w.vasteOpbergmogelijkheden

/-- Een volledig ingericht woongedeelte. -/
def voorbeeldWoongedeelte : Woongedeelte := ⟨true, true, true, true, true⟩

/-- Een busje met alleen een matras en een tafel is geen kampeerwagen; met alles erop en eraan
wel. -/
example :
    art1_1_kampeerwagen { woongedeelte := some voorbeeldWoongedeelte } = true ∧
    art1_1_kampeerwagen { woongedeelte := some { tafel := true, vasteSlaapgelegenheid := true } } =
      false := by decide

end Wetgeving.RegelingVoertuigen
