import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Schenking

/-!
# Samenhang: schenking (Boek 7, titel 3) met het erfrecht van Boek 4 en het bewind van Boek 1

Waar een schenking of verzekering na de dood van de gever de regels van een testament volgt, en waar niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Loopt naast curatele een schenkingsbewind, dan kan één kantonrechter beide doen** (art. 1:12 lid 4), net als bij een testamentair bewind. Is het bewind niet schriftelijk ingesteld, dan bestaat het niet (art. 7:182 lid 1). Na de aanwijzing telt de
woonplaats van de betrokkene, anders die van de bewindvoerder. -/
theorem art1_12_schenkingsbewind (d : Dag) (a : Bool) (p : Woonpersoon) (w : Plaats) (h : p.bewindvoerder = some w) : let b : Schenkingsbewind := { uitgevoerd := d }
    p.woonplaats (.bevoegdeRechterAnderBewind true b.geldig true) = p.eigen.woonplaats ∧ p.woonplaats (.bevoegdeRechterAnderBewind true b.geldig false) = some w ∧
    art1_12_lid4_eenRechter true { b with schriftelijkAanbod := false }.geldig a = false := by
  have g : ({ uitgevoerd := d } : Schenkingsbewind).geldig = true := rfl
  have g' : ({ uitgevoerd := d, schriftelijkAanbod := false } : Schenkingsbewind).geldig = false := rfl
  simp [Woonpersoon.woonplaats, art1_12_lid4_eenRechter, h, g, g']

/-- **Het bewind over een schenking en dat over een erfenis eindigen verschillend als de gever er nog is.** Na een gezamenlijk besluit van gever en ontvanger blijft van het schenkingsbewind alleen het belang van een ander over; bij een erfenis blijft juist het belang van de rechthebbende
over, want daar beslist hij samen met die ander (art. 4:179 lid 1 en 7:182 lid 2 onder b). -/
theorem art7_182_art4_179 (d : Dag) (g : Bool) : let belang : Bewindbelang := { rechthebbende := true, ander := true, gemeenschappelijk := g }
    ({ uitgevoerd := d, belang := belang } : Schenkingsbewind).naBesluit true = { belang with rechthebbende := false } ∧ (Bewindseinde.gemeenschappelijkBesluit true true).rest belang = { belang with ander := false } := ⟨rfl, rfl⟩

/-- Art. 7:177 lid 1 met art. 4:126 lid 1: is deze schenking na het overlijden een legaat voor de inkorting en de schuldeisers? Alleen als zij niet is vervallen en nog moet worden uitgevoerd. -/
@[artikel "7:177" 1, artikel "4:126" 1]
def Doodsschenking.alsLegaat (s : Doodsschenking) : Bool := s.blijftBestaan && GiftBijDode.gift.alsLegaat s.alUitgevoerd

/-- **Een belofte op een briefje komt niet eens aan de legitieme toe: zij is vervallen.** Staat zij bij de notaris, dan geldt zij als legaat; is het geld al gegeven, dan is het een gewone gift, die vijf jaar meetelt (art. 4:67). -/
theorem art7_177_art4_126 : ({ akte := .onderhands true true true } : Doodsschenking).alsLegaat = false ∧ ({ akte := .notarieel } : Doodsschenking).alsLegaat = true ∧ ({ akte := .notarieel, alUitgevoerd := true } : Doodsschenking).alsLegaat = false ∧
    ({ akte := .onderhands true true true, inhoud := .klerenOfSieraden } : Doodsschenking).alsLegaat = true ∧
    let gift : Gift := { vorm := .gewoon 50000, prestatie := Datum.nr ⟨2020, 4, 1⟩ }; gift.inAanmerking (Datum.nr ⟨2025, 4, 1⟩) = true ∧ gift.inAanmerking (Datum.nr ⟨2025, 4, 2⟩) = false := by decide +kernel

/-- **Wat de verzekeraar aan de begunstigde uitkeert, kan de onterfde dochter drie jaar lang gedeeltelijk terugvragen**, tot hoogstens de waarde van de gift (art. 4:127 en 7:188). Diende de polis om een schuld te betalen, dan is die waarde nul. -/
theorem art7_188_art4_127 : let b : Begunstiging := { uitkering := 10000000, ingehouden := 1000000 }; let u := Datum.nr ⟨2026, 3, 1⟩
    art4_127_vergoeding b.waardeGift 0 u (Datum.nr ⟨2029, 3, 1⟩) false = some (.gezamenlijkeErfgenamen, 9000000) ∧ art4_127_vergoeding b.waardeGift 0 u (Datum.nr ⟨2029, 3, 2⟩) false = none ∧ { b with nakomingAndereVerbintenis := true }.waardeGift = 0 := by decide +kernel

/-- **Een schenking aan de verpleegkundige en een legaat aan haar worden op dezelfde manier ingeperkt**: alleen voor zover iemand nadeel heeft (art. 4:62 lid 1 en 7:178 lid 5). -/
theorem art7_178_art4_62 (s n : Nat) : art7_178_vernietigd s n = art4_62_vernietigd s n ∧ art7_178_vernietigd s n ≤ s := ⟨rfl, Nat.min_le_left ..⟩

end Wetgeving.BurgerlijkWetboek
