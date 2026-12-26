import Wetgeving.Rijk.WetLuchtvaart.H08a.Gegevens
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# Wet luchtvaart en Wet open overheid

Iemand vraagt de minister om gegevens die een luchthaven heeft aangeleverd (art. 8a.53a), of om gegevens over een militaire luchthaven (art. 8a.60a en
10.19). Art. 8.8 Woo laat bijzondere regels uit de bijlage voorgaan.
-/

namespace Wetgeving.WetLuchtvaart

open WetOpenOverheid (bijlageVan Uitzonderingsgrond)

/-- **Bevinding: de bijlage van de Woo kent alleen art. 10.19, niet art. 8a.60a.** Voor een Nederlandse militaire luchthaven gaat de geheimhouding zeker voor. Voor
een buitenlandse zoals Geilenkirchen moet je aannemen dat "van overeenkomstige toepassing" ook voor de bijlage telt. -/
theorem art8a_60a_nietInBijlage (g : Luchthavengegeven) (hm : g.militair = true) (hb : g.buitenlands = true) (ha : g.aangewezen = true) :
    art8a_60a_nietOpenbaar g = true ∧ art10_19_nietOpenbaar g = false ∧ bijlageVan "Wet luchtvaart" = ["de artikelen 7.1 en 10.19"] := by
  refine ⟨by simp [art8a_60a_nietOpenbaar, hm, hb, ha], by simp [art10_19_nietOpenbaar, hb], by decide +kernel⟩

/-- **Het stempel "bedrijfsvertrouwelijk" houdt uitstootcijfers niet geheim.** De exploitant moet de gegevens geven en mag aangeven wat vertrouwelijk is (art.
8a.53a lid 2), maar voor informatie over emissies kan de minister op die grond geen Woo-verzoek weigeren. Voor gewone bedrijfsgegevens kan dat wel. -/
theorem art8a_53a_stempelHelptNietBijEmissies (v : Gegevensverzoek) (h : art8a_53a_moetVerstrekken v = true) (ernstig weegtOp : Bool) :
    v.aan ≠ .andereBurgerluchthaven ∧
      Uitzonderingsgrond.magWeigeren (.vertrouwelijkeBedrijfsgegevens ernstig) .emissies weegtOp = false ∧
      Uitzonderingsgrond.magWeigeren (.vertrouwelijkeBedrijfsgegevens ernstig) .gewoon weegtOp = true := by
  refine ⟨fun hn => ?_, by cases ernstig <;> cases weegtOp <;> rfl, by cases ernstig <;> cases weegtOp <;> rfl⟩
  have : (v.aan != .andereBurgerluchthaven) = false := by rw [hn]; decide
  simp [art8a_53a_moetVerstrekken, this] at h

end Wetgeving.WetLuchtvaart
